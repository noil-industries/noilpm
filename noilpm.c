#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _XOPEN_SOURCE 700
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <ftw.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

typedef char path[PATH_MAX];

static path staging;
static struct stat state_inode;

static void fail(const char *fmt, ...)
{
	va_list ap;

	fprintf(stderr, "noilpm: ");
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	fputc('\n', stderr);
	exit(1);
}

static void sysfail(const char *name)
{
	fail("%s: %s", name, strerror(errno));
}

static void join(path out, const char *dir, const char *name)
{
	int n = snprintf(out, PATH_MAX, "%s/%s", dir, name);
	if (n < 0 || n >= PATH_MAX)
		fail("path too long under %s", dir);
}

static struct stat inspect(const char *name)
{
	struct stat st;
	if (lstat(name, &st) < 0)
		sysfail(name);
	return st;
}

static void directory(const char *name)
{
	if (mkdir(name, 0755) < 0 && errno != EEXIST)
		sysfail(name);
	if (!S_ISDIR(inspect(name).st_mode))
		fail("%s must be a directory", name);
}

static DIR *entries(const char *name)
{
	if (!S_ISDIR(inspect(name).st_mode))
		fail("%s must be a directory", name);
	DIR *d = opendir(name);
	if (!d)
		sysfail(name);
	return d;
}

static const char *next(DIR *d)
{
	struct dirent *e;
	for (;;) {
		errno = 0;
		e = readdir(d);
		if (!e) {
			if (errno)
				sysfail("readdir");
			return NULL;
		}
		if (strcmp(e->d_name, ".") && strcmp(e->d_name, ".."))
			return e->d_name;
	}
}

static void valid_name(const char *name)
{
	const char *letters = "abcdefghijklmnopqrstuvwxyz0123456789";
	if (!*name || !strchr(letters, *name) || strlen(name) > 80 ||
	    name[strspn(name, "abcdefghijklmnopqrstuvwxyz0123456789.+_-")])
		fail("invalid package name '%s'", name);
}

static FILE *open_regular(const char *name)
{
	int fd = open(name, O_RDONLY | O_NONBLOCK | O_NOFOLLOW);
	struct stat st;
	if (fd < 0 || fstat(fd, &st) < 0)
		sysfail(name);
	if (!S_ISREG(st.st_mode))
		fail("expected regular file: %s", name);
	FILE *f = fdopen(fd, "rb");
	if (!f)
		sysfail(name);
	return f;
}

static unsigned long revision(const char *pkg)
{
	path file;
	int c;
	unsigned long v = 0;

	join(file, pkg, "revision");
	FILE *f = open_regular(file);
	c = getc(f);
	if (c < '1' || c > '9')
		fail("invalid revision in %s", file);
	do {
		unsigned long digit = (unsigned long)(c - '0');
		if (v > (ULONG_MAX - digit) / 10)
			fail("revision too large in %s", file);
		v = v * 10 + digit;
		c = getc(f);
	} while (c >= '0' && c <= '9');
	if (c == '\n')
		c = getc(f);
	if (c != EOF || ferror(f))
		fail("invalid revision in %s", file);
	fclose(f);
	return v;
}

static void copy_file(const char *src, const char *dst, mode_t mode)
{
	FILE *in = open_regular(src);
	int fd = open(dst, O_WRONLY | O_CREAT | O_EXCL, 0600);
	if (fd < 0)
		sysfail(dst);
	FILE *out = fdopen(fd, "wb");
	char buf[32768];
	size_t n;
	if (!out)
		sysfail(dst);
	while ((n = fread(buf, 1, sizeof(buf), in)) != 0)
		if (fwrite(buf, 1, n, out) != n)
			sysfail(dst);
	if (ferror(in))
		sysfail(src);
	fclose(in);
	if (fchmod(fileno(out), mode & 0111 ? 0755 : 0644) < 0 ||
	    fclose(out) != 0)
		sysfail(dst);
}

static void copy_tree(const char *src, const char *dst, unsigned depth)
{
	struct stat st = inspect(src);
	if (depth > 64)
		fail("package path nested too deeply: %s", src);
	if (S_ISDIR(st.st_mode)) {
		const char *name;
		if (st.st_dev == state_inode.st_dev && st.st_ino == state_inode.st_ino)
			fail("repository contains noilpm state");
		DIR *d = entries(src);
		if (mkdir(dst, 0755) < 0)
			sysfail(dst);
		while ((name = next(d))) {
			path from, to;
			join(from, src, name);
			join(to, dst, name);
			copy_tree(from, to, depth + 1);
		}
		closedir(d);
		return;
	}
	if (!S_ISREG(st.st_mode))
		fail("unsupported package file: %s", src);
	copy_file(src, dst, st.st_mode);
}

static int remove_entry(const char *file, const struct stat *st, int type,
	struct FTW *info)
{
	(void)st;
	(void)type;
	(void)info;
	return remove(file);
}

static void discard(const char *dir)
{
	if (nftw(dir, remove_entry, 16, FTW_DEPTH | FTW_PHYS) < 0)
		fprintf(stderr, "noilpm: cleanup %s: %s\n", dir, strerror(errno));
}

static void cleanup(void)
{
	if (*staging)
		discard(staging);
}

/* Publish one pointer atomically while holding the state directory lock. */
static void publish(const char *target, const char *name)
{
	if (unlink(".next") < 0 && errno != ENOENT)
		sysfail(".next");
	if (symlink(target, ".next") < 0 || rename(".next", name) < 0)
		sysfail(name);
}

static int target_of(const char *link, path target)
{
	ssize_t n = readlink(link, target, PATH_MAX - 1);
	if (n < 0 && errno == ENOENT)
		return 0;
	if (n < 0)
		sysfail(link);
	if (n == PATH_MAX - 1)
		fail("link too long: %s", link);
	target[n] = 0;
	return 1;
}

static int package_entry(const struct dirent *entry)
{
	return strcmp(entry->d_name, ".") && strcmp(entry->d_name, "..");
}

static void list_packages(const char *state, const char *bundled)
{
	path current, snapshot, cached;
	const char *repo = bundled;
	int lock = open(state, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
	if (lock < 0 && errno != ENOENT)
		sysfail(state);
	if (lock >= 0) {
		if (flock(lock, LOCK_SH) < 0)
			sysfail(state);
		join(current, state, "current");
		if (target_of(current, snapshot)) {
			join(cached, state, snapshot);
			repo = cached;
		}
	}

	struct dirent **packages;
	int count = scandir(repo, &packages, package_entry, alphasort);
	if (count < 0)
		sysfail(repo);
	for (int i = 0; i < count; i++) {
		const char *name = packages[i]->d_name;
		valid_name(name);
		puts(name);
		free(packages[i]);
	}
	free(packages);
	if (lock >= 0)
		close(lock);
	if (fflush(stdout) == EOF || ferror(stdout))
		sysfail("listing packages");
}

static void update(const char *repo)
{
	DIR *d = entries(repo);
	const char *name;
	strcpy(staging, "snapshot.XXXXXX");
	if (!mkdtemp(staging)) {
		*staging = 0;
		sysfail("mkdtemp");
	}
	while ((name = next(d))) {
		path src, dst, from, to, cmd;
		valid_name(name);
		join(src, repo, name);
		join(dst, staging, name);
		if (!S_ISDIR(inspect(src).st_mode))
			fail("expected package directory: %s", src);
		if (mkdir(dst, 0755) < 0)
			sysfail(dst);
		join(from, src, "revision");
		join(to, dst, "revision");
		copy_file(from, to, 0644);
		(void)revision(dst);
		join(from, src, "files");
		join(to, dst, "files");
		copy_tree(from, to, 0);
		join(cmd, to, name);
		struct stat st = inspect(cmd);
		if (!S_ISREG(st.st_mode) || !(st.st_mode & 0111))
			fail("missing executable entry point: %s", cmd);
	}
	closedir(d);
	if (chmod(staging, 0755) < 0)
		sysfail(staging);
	publish(staging, "current");
	*staging = 0;
	puts("Repository updated.");
}

static void change(const char *action, const char *name)
{
	path link, old, snapshot, pkg, target;
	valid_name(name);
	join(link, "bin", name);
	int installed = target_of(link, old);
	if (!strcmp(action, "uninstall")) {
		if (!installed)
			fail("%s is not installed", name);
		if (unlink(link) < 0)
			sysfail(link);
		printf("Uninstalled %s\n", name);
		return;
	}
	int upgrade = !strcmp(action, "upgrade");
	if (upgrade && !installed)
		fail("%s is not installed", name);
	if (!upgrade && installed)
		fail("%s is already installed", name);
	if (!target_of("current", snapshot))
		fail("run noilpm update first");
	join(pkg, snapshot, name);
	struct stat st;
	if (lstat(pkg, &st) < 0) {
		if (errno != ENOENT)
			sysfail(pkg);
		if (!upgrade)
			fail("%s is unavailable", name);
		printf("Keeping %s (absent from repository)\n", name);
		return;
	}
	unsigned long v = revision(pkg);
	if (upgrade) {
		char *suffix = strrchr(old, '/');
		if (strncmp(old, "../snapshot.", 12) || !suffix || strcmp(suffix + 1, name))
			fail("invalid installed link: %s", link);
		*suffix = 0;
		suffix = strrchr(old, '/');
		if (!suffix || strcmp(suffix, "/files"))
			fail("invalid installed link: %s", link);
		*suffix = 0;
		unsigned long before = revision(old + 3);
		if (v <= before) {
			printf("Keeping %s %lu\n", name, before);
			return;
		}
	}
	path base, files;
	join(base, "..", pkg);
	join(files, base, "files");
	join(target, files, name);
	publish(target, link);
	printf("%s %s %lu\n", upgrade ? "Upgraded" : "Installed", name, v);
}

/* Old snapshots stay available while any installed command uses them. */
static void collect(void)
{
	path current = "", target;
	target_of("current", current);
	DIR *d = entries(".");
	const char *snap;
	while ((snap = next(d))) {
		if (strncmp(snap, "snapshot.", 9) || !strcmp(current, snap))
			continue;
		DIR *bins = entries("bin");
		const char *name;
		int used = 0;
		while ((name = next(bins))) {
			path link;
			join(link, "bin", name);
			if (target_of(link, target) && !strncmp(target, "../", 3) &&
			    !strncmp(target + 3, snap, strlen(snap)) &&
			    target[3 + strlen(snap)] == '/') {
				used = 1;
				break;
			}
		}
		closedir(bins);
		if (!used)
			discard(snap);
	}
	closedir(d);
}

// argc counts the arguments, including the program name. argv holds their strings.
int main(int argc, char **argv)
{
	// Keep the accepted command forms in one string for help and error messages.
	const char *usage =
		"Usage: noilpm list | update [REPOSITORY] | install NAME"
		" | uninstall NAME | upgrade [NAME]";

	// Match --help only when it is the sole argument. strcmp returns zero on a match.
	if (argc == 2 && !strcmp(argv[1], "--help")) {
		// Print the usage text and a newline.
		puts(usage);
		// Exit successfully after showing help.
		return 0;
	}

	// Use the first argument as the command, or an empty string if it is missing.
	const char *action = argc > 1 ? argv[1] : "";
	// Record whether the user requested a package listing.
	int list = !strcmp(action, "list");
	// Record whether the user requested a repository update.
	int refresh = !strcmp(action, "update");
	// Record whether the user requested a package upgrade.
	int upgrade = !strcmp(action, "upgrade");

	// Read the root directory override from the environment.
	const char *root = getenv("NOILPM_ROOT");
	// Check whether the variable is unset or contains an empty string.
	if (!root || !*root)
		// Default to the filesystem root.
		root = "/";

	// Reserve storage for the four paths used below.
	path opt, state, repo, bundled;
	// Build the path to opt under the chosen root.
	join(opt, root, "opt");
	// Build the package manager's state path under opt.
	join(state, opt, "noilpm");
	// Both update and list can use the bundled repository.
	if (refresh || list)
		// Build its path under the chosen root.
		join(bundled, root, "usr/share/noilpm/repository");

	// List packages before setting up for commands that change state.
	if (list) {
		// The list command takes no additional arguments.
		if (argc != 2)
			// Print the usage error and exit.
			fail("%s", usage);
		// Print names from the current snapshot, or the bundled repository as a fallback.
		list_packages(state, bundled);
		// Exit successfully after listing packages.
		return 0;
	}

	// Reject unknown commands. The update and upgrade commands take an optional argument.
	// install and uninstall each require exactly one package name.
	if (!(refresh || upgrade || !strcmp(action, "install") ||
	      !strcmp(action, "uninstall")) ||
	    argc > 3 || argc < ((refresh || upgrade) ? 2 : 3))
		fail("%s", usage);

	// Only update takes a repository path. Other commands take a package name.
	if (!refresh && argc == 3)
		// Validate the name before using it.
		valid_name(argv[2]);

	// Resolve the update source before changing the working directory.
	if (refresh) {
		// Use the supplied repository path or fall back to the bundled one.
		const char *source = argc == 3 ? argv[2] : bundled;
		// Write the canonical absolute path into repo and check for failure.
		if (!realpath(source, repo))
			// Report the system error for the source path and exit.
			sysfail(source);
	}

	// Mask out group and other write permissions on newly created files and directories.
	umask(022);
	// Ensure the opt directory exists.
	directory(opt);
	// Ensure the package manager's state directory exists.
	directory(state);
	// Make state the working directory for subsequent relative paths.
	if (chdir(state) < 0)
		// Report the failure to enter the directory.
		sysfail(state);

	// Open the current directory to get a file descriptor for locking.
	int lock = open(".", O_RDONLY);
	// Check the descriptor, acquire an exclusive lock, then save the directory metadata.
	if (lock < 0 || flock(lock, LOCK_EX) < 0 ||
	    fstat(lock, &state_inode) < 0)
		// Report the system error associated with the state directory.
		sysfail(state);

	// Ensure the bin directory exists inside the state directory.
	directory("bin");
	// Remove any leftover staging directory on normal exit.
	atexit(cleanup);

	// Dispatch the update command.
	if (refresh)
		// Update from the resolved repository path.
		update(repo);
	// A package name selects a single-package operation.
	else if (argc == 3)
		// Install, uninstall, or upgrade the named package.
		change(action, argv[2]);
	// The remaining case is upgrade with no package name.
	else {
		// Open the installed-package directory for iteration.
		DIR *d = entries("bin");
		// Hold the current entry's name.
		const char *name;

		// Save names before upgrades replace directory entries.
		char **names = NULL;
		// Track how many names have been saved.
		size_t count = 0;
		// Read names until the directory ends, skipping "." and "..".
		while ((name = next(d))) {
			// Grow the array by one pointer.
			char **p = realloc(names, (count + 1) * sizeof(*names));
			// If resizing succeeded, copy the name and check that allocation too.
			if (!p || !(p[count] = strdup(name)))
				// Report an allocation failure and exit.
				sysfail("upgrade");
			// Keep the resized array, which realloc may have moved.
			names = p;
			// Count the newly saved name.
			count++;
		}
		// Close the directory before upgrades start replacing entries.
		closedir(d);

		// Visit every package name in the snapshot.
		for (size_t i = 0; i < count; i++) {
			// Upgrade this package.
			change(action, names[i]);
			// Release the copied name.
			free(names[i]);
		}
		// Release the array of pointers.
		free(names);
		// Check whether the snapshot of installed names is empty.
		if (!count)
			// Tell the user there was nothing to upgrade.
			puts("No installed packages.");
	}

	// Remove old repository snapshots that no installed command uses.
	collect();
	// Exit successfully. The registered cleanup function runs on exit.
	return 0;
}
