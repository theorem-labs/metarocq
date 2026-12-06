# BET-2428's build Job (plan.md v20, T2): BET-1402's w4-builds/build.sh with these changes only. Inputs from $IN
# (in/bet/bet2428/build-inputs) and outputs to $DEST (results/BET-2428/bench/build-outputs/<commit>, or
# <commit>-test-suite), both given by render_build.py. With WITH_TEST_SUITE=1 the build is k3's build of one tree
# (Verification document v4, k3; plan.md v25, T6; k3_build below): the eight required targets, then erasure,
# erasure-plugin, the test-suite, its checks and the added tests (ADDED_TESTS) keep-going, each with its own log and
# exit, and k3-inventory.json; the install loop keeps the seven TARGETS. extracted-src.tar.gz (safechecker-plugin/src
# after the build) is uploaded on success and on failure. The pod's time reports come from reports.sh, which
# render_build.py puts before this file: start.json before any work, the work (the done check, main and the uploads)
# in the background beside the beat loop, end.json once.
set -uo pipefail
umask 022
: "${HOST:?}" "${CHECKER:?}" "${COMMIT:?}" "${IMAGE_DIGEST:?}" "${PATCH:?}" "${INPUTS:?}" "${JOBS:?}" "${IN:?}" "${DEST:?}" "${WITH_TEST_SUITE:?}"
case $WITH_TEST_SUITE in
  0 | 1) ;;
  *) echo "WITH_TEST_SUITE is '$WITH_TEST_SUITE', neither 0 nor 1; refusing"; exit 2 ;;
esac
TARGETS="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin"
OUT=/scratch/out SRC=/scratch/src
mkdir -p "$OUT" "$SRC" /scratch/in /scratch/cache
export XDG_CACHE_HOME=/scratch/cache DUNE_CACHE=disabled

# GCS through the metadata server's token, standard library only (the host image has no gcloud).
# No shell tracing anywhere in this script: the token must not reach the log.
cat > /scratch/gcs.py <<'PY'
import http.client, json, os, sys, urllib.error, urllib.parse, urllib.request
MD = "http://metadata.google.internal/computeMetadata/v1/instance/service-accounts/default/token"
def token():
    req = urllib.request.Request(MD, headers={"Metadata-Flavor": "Google"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)["access_token"]
def split(url):
    assert url.startswith("gs://"), url
    bucket, _, name = url[5:].partition("/")
    return bucket, urllib.parse.quote(name, safe="")
def exists(url):
    b, o = split(url)
    req = urllib.request.Request(f"https://storage.googleapis.com/storage/v1/b/{b}/o/{o}", headers={"Authorization": "Bearer " + token()})
    try:
        with urllib.request.urlopen(req, timeout=60):
            return 0
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return 1
        print(f"gcs exists {url}: HTTP {e.code}", file=sys.stderr)
        return 2
def get(url, dest):
    b, o = split(url)
    req = urllib.request.Request(f"https://storage.googleapis.com/storage/v1/b/{b}/o/{o}?alt=media", headers={"Authorization": "Bearer " + token()})
    try:
        with urllib.request.urlopen(req, timeout=600) as r, open(dest, "wb") as f:
            while True:
                chunk = r.read(1 << 20)
                if not chunk:
                    break
                f.write(chunk)
    except urllib.error.HTTPError as e:
        print(f"gcs get {url}: HTTP {e.code}", file=sys.stderr)
        return 1
    print(f"downloaded {url} ({os.path.getsize(dest)} bytes)")
    return 0
def put(src, url):
    b, o = split(url)
    size = os.path.getsize(src)
    conn = http.client.HTTPSConnection("storage.googleapis.com", timeout=900, blocksize=1 << 20)
    path = f"/upload/storage/v1/b/{b}/o?uploadType=media&ifGenerationMatch=0&name={o}"
    with open(src, "rb") as f:
        conn.request("POST", path, body=f, headers={"Authorization": "Bearer " + token(), "Content-Type": "application/octet-stream", "Content-Length": str(size)})
        r = conn.getresponse()
        body = r.read()
    if r.status != 200:
        print(f"gcs put {url}: HTTP {r.status} {body[:300]!r}", file=sys.stderr)
        return 1
    print(f"uploaded {url} ({size} bytes)")
    return 0
cmd = sys.argv[1]
sys.exit({"exists": lambda: exists(sys.argv[2]), "get": lambda: get(sys.argv[2], sys.argv[3]), "put": lambda: put(sys.argv[2], sys.argv[3])}[cmd]())
PY

# k3's inventory helper (/scratch/k3-inventory.py, standard library) and its rule for ADDED_TESTS, the .vo targets of
# test-suite/ that the change adds (space-separated, empty for none): only a build with the test-suite takes them.
# bench/k3.py loads this same text as a module (k3.helper()), so the host reads the inventory by the writer's rules.
if [ "$WITH_TEST_SUITE" = 1 ]; then
  [ "${ADDED_TESTS+set}" = set ] || { echo "ADDED_TESTS is unset: a build with the test-suite takes it (empty for none); refusing"; exit 2; }
  cat > /scratch/k3-inventory.py <<'K3PY'
"""k3's inventory of one tree (Verification document v4, k3; plan.md v25, T6), written by build.sh with
WITH_TEST_SUITE=1 after its k3 commands, and read by bench/k3.py, which loads this text from build.sh as a module.

  python3 k3-inventory.py targets -- "<ADDED_TESTS>"  exit 0; 2 naming the refused target
  python3 k3-inventory.py write --tree=DIR --logs=DIR --commit=HEX --ocamlpath=TEXT [--inherited=TEXT]
      --added-tests="<ADDED_TESTS>" --out=FILE      exit 0 written; 1 refused, naming the reason
(each value after "--" or "=": a value that starts with "-" is never read as an option)

The inventory (FORMAT 1, KEYS): the commit; the OCAMLPATH the commands ran with and the inherited one it ends with
(null: unset); each command of FIXED with its exit; each check (check-<i>) and added target (added-<i>) with its exit;
for each .v file that PROJECTS' project files list, its state: compiled (its .vo exists: the tree is fresh), failed
(its log holds a Rocq error located in it) or blocked (neither); for each added target, compiled, failed, blocked or
missing (no .v source); the tree's own test-suite/Makefile checks (makefile_checks); and the lines that show a tool,
configuration or missing-package error (tool_errors, at most TOOL_LINES of tool_errors_total), which k3 refuses as no
comparison.
"""
import argparse
import json
import os
import posixpath
import re
import sys

FORMAT = 1
KEYS = frozenset(("format", "commit", "ocamlpath", "ocamlpath_inherited", "added_tests", "commands", "checks", "added",
                  "projects", "makefile_checks", "tool_errors", "tool_errors_total"))
#: build.sh's k3 commands before the checks and the added targets, in order, each with the directory its make reads
#: paths against (its -C directory).
FIXED = {"required": ".", "erasure": "erasure", "erasure-plugin": "erasure-plugin", "test-suite-makefile": "test-suite",
         "test-suite": "test-suite"}
#: The keep-going commands; each project's errors are read from its own command's log (the test-suite's also from
#: the added targets' logs).
KEEP_GOING = ("erasure", "erasure-plugin", "test-suite")
#: Each project (its directory) and the project files that list its .v files.
PROJECTS = (("erasure", ("_RocqProject.in",)), ("erasure-plugin", ("_RocqProject.in", "_PluginProject.in")),
            ("test-suite", ("_RocqProject.in",)))
STATES = ("compiled", "failed", "blocked")
ADDED_STATES = ("compiled", "failed", "blocked", "missing")
TOOL_LINES = 50
TEXT_CHARS = 300
_COMMIT = re.compile(r"[0-9a-f]{40}")
_TARGET = re.compile(r"(?:[A-Za-z0-9_][A-Za-z0-9_-]*/)*[A-Za-z0-9_][A-Za-z0-9_-]*\.vo")
#: Rocq's location line of a message; an error's next line starts with "Error:".
_FILE = re.compile(r'File "(?P<path>[^"]+)", line \d+, characters \d+-\d+:')
#: GNU make's line for a make level that enters a directory (-C, and -w in its sub-makes; a make in another directory
#: always prints one, so a level's entry stands until the level enters another).
_ENTER = re.compile(r"make(?:\[(?P<level>\d+)\])?: Entering directory [`'](?P<dir>.+)'")
#: GNU make's line for a recipe that failed ("Deleting file" lines are left out by the reader).
_RECIPE = re.compile(r"make(?:\[(?P<level>\d+)\])?: \*\*\* \[(?:.+?:\d+: )?(?P<target>[^\]]+)\] (?P<what>.+)")
_NO_RULE = re.compile(r"make(?:\[(?P<level>\d+)\])?: \*\*\* No rule to make target [`'](?P<target>[^']+)'.*")
#: The lines of a tool that is not there or does not run, a configuration that does not hold, or a package or library
#: that is not found.
_TOOL = tuple(re.compile(pattern) for pattern in (
    r"^(?:\S*/)?(?:sh|bash|dash|env)(?:: line \d+|: \d+)?: .*(?:not found|No such file or directory)$",
    r"^make(?:\[\d+\])?: (?!\*\*\*).*: (?:Command not found|No such file or directory)$",
    r"Findlib error",
    r"^ocamlfind: Package .* not found",
    r"Cannot find a physical path bound to logical path",
    r"Unable to locate library",
    r"Cannot find library",
    r"Dynlink error",
    r"makes inconsistent assumptions over",
    r"is required and has not been found in the loadpath",
))


def targets_refusal(targets):
    """Why these words cannot be k3's added targets, or None: each a .vo target below test-suite/, none twice."""
    seen = set()
    for target in targets:
        if not isinstance(target, str) or not _TARGET.fullmatch(target):
            return f"{target!r} is not a .vo target below test-suite/ (segments of letters, digits, _ and -, ending .vo)"
        if target in seen:
            return f"{target!r} is given twice"
        seen.add(target)
    return None


def project_files(text, what):
    """The .v files a project file lists, in order: its lines that are neither empty, comments nor options, one word a
    line; a word of another kind (.ml, .mli, .mlg, .mlpack, META) is not a .v file. ValueError for a line of words."""
    files = []
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("-"):
            continue
        if len(line.split()) != 1:
            raise ValueError(f"{what} line {number} is not one file: {line}")
        if line.endswith(".v"):
            files.append(line)
    return files


def makefile_checks(text):
    """The checks of test-suite/Makefile that k3 runs one by one: the recipe lines of `bugs` but its one suite make
    ($(MAKE) -f Makefile.rocq ...), then the recipe lines of each other prerequisite of `all`, $(MAKE) read as make.
    ValueError for a Makefile of another shape."""
    rules, current = {}, None
    for line in text.splitlines():
        if line.startswith("\t"):
            if current is not None:
                rules[current][1].append(line.strip())
            continue
        current = None
        match = re.match(r"([A-Za-z0-9_][A-Za-z0-9_.-]*)\s*:(?![:=])\s*(.*)$", line)  # not a special target (.PHONY)
        if match:
            current = match[1]
            if current in rules:
                raise ValueError(f"test-suite/Makefile has two rules for {current}")
            rules[current] = (match[2].split(), [])
    for target in ("all", "bugs"):
        if target not in rules:
            raise ValueError(f"test-suite/Makefile has no rule for {target}")
    if "bugs" not in rules["all"][0]:
        raise ValueError("test-suite/Makefile's all does not make bugs")
    suite = [line for line in rules["bugs"][1] if line.startswith("$(MAKE) -f Makefile.rocq")]
    if len(suite) != 1:
        raise ValueError(f"test-suite/Makefile's bugs holds {len(suite)} suite makes ($(MAKE) -f Makefile.rocq), not 1")
    lines = [line for line in rules["bugs"][1] if line not in suite]
    for target in rules["all"][0]:
        if target != "bugs":
            if target not in rules or not rules[target][1]:
                raise ValueError(f"test-suite/Makefile's all makes {target}, which has no recipe")
            lines += rules[target][1]
    checks = []
    for line in lines:
        command = line.replace("$(MAKE)", "make")
        if "$" in command or command.startswith(("@", "-", "+")) or not command:
            raise ValueError(f"test-suite/Makefile's recipe line {line!r} is not a command k3 runs as it is")
        checks.append(command)
    return checks


def _tree_path(path, base, tree):
    """A path a log prints, relative to the tree: an absolute one inside the tree, or one relative to base."""
    if path.startswith("/"):
        relative = posixpath.relpath(path, tree)
        return path if relative.split("/")[0] == ".." else relative
    return posixpath.normpath(posixpath.join(base, path))


def read_log(text, cwd, tree):
    """The facts of one command's log: (Rocq errors {tree path of a .v: its message}, failed recipes {tree path of the
    target: make's line}, [(tree path of a target make has no rule for, the line)], [tool line]). A make line's path
    is read against the directory its make level entered, or the nearest level above it that did (a sub-make without
    -C runs where its parent does), else cwd; a Rocq location is read against cwd."""
    errors, failed, no_rule, tool, dirs = {}, {}, [], [], {}

    def base(level):
        above = [entered for entered in dirs if entered <= int(level or 0)]
        return dirs[max(above)] if above else cwd

    lines = text.split("\n")
    for index, line in enumerate(lines):
        match = _ENTER.match(line)
        if match:
            dirs[int(match["level"] or 0)] = _tree_path(match["dir"], ".", tree)
            continue
        match = _FILE.fullmatch(line)
        if match and index + 1 < len(lines) and lines[index + 1].startswith("Error:"):
            message = lines[index + 1][len("Error:"):].strip()
            if not message and index + 2 < len(lines):
                message = lines[index + 2].strip()
            errors.setdefault(_tree_path(match["path"], cwd, tree), message[:TEXT_CHARS])
            continue
        match = _RECIPE.fullmatch(line)
        if match and not match["what"].startswith("Deleting file"):
            failed.setdefault(_tree_path(match["target"], base(match["level"]), tree), line)
            continue
        match = _NO_RULE.fullmatch(line)
        if match:
            no_rule.append((_tree_path(match["target"], base(match["level"]), tree), line))
            continue
        if any(pattern.search(line) for pattern in _TOOL):
            tool.append(line)
    return errors, failed, no_rule, tool


def _cwd(name):
    return FIXED.get(name, "test-suite")


def _read(path, *, strict):
    with open(path, encoding="utf-8", errors="strict" if strict else "replace") as handle:
        return handle.read()


def read_commands(path):
    """commands.tsv of build.sh's k3_run: (name, directory, exit, command) a line, in run order."""
    rows = []
    for number, line in enumerate(_read(path, strict=True).splitlines(), 1):
        parts = line.split("\t")
        if len(parts) != 4 or not re.fullmatch(r"[0-9]+", parts[2]):
            raise ValueError(f"commands.tsv line {number} is not a name, a directory, an exit and a command")
        rows.append((parts[0], parts[1], int(parts[2]), parts[3]))
    return rows


def inventory(tree, logs, commit, ocamlpath, inherited, added_tests):
    """The inventory of the tree at ``tree`` from the logs and commands.tsv in ``logs`` (module docstring)."""
    if not _COMMIT.fullmatch(commit):
        raise ValueError(f"the commit {commit!r} is not 40 lower-case hex")
    why = targets_refusal(added_tests)
    if why is not None:
        raise ValueError(f"ADDED_TESTS: {why}")
    rows = read_commands(os.path.join(logs, "commands.tsv"))
    names = [row[0] for row in rows]
    checks = [name for name in names if name.startswith("check-")]
    expected = [*FIXED, *(f"check-{i}" for i in range(1, len(checks) + 1)),
                *(f"added-{i}" for i in range(1, len(added_tests) + 1))]
    if names != expected:
        raise ValueError(f"commands.tsv runs {', '.join(names)}, not {', '.join(expected)}")
    if rows[0][2] != 0:
        raise ValueError(f"the eight required targets exited {rows[0][2]}: build.sh writes no inventory then")
    by_name = {row[0]: row for row in rows}
    facts = {name: read_log(_read(os.path.join(logs, f"{name}.log"), strict=False), _cwd(name), tree) for name in names}
    added_paths = {f"added-{i}": posixpath.join("test-suite", target) for i, target in enumerate(added_tests, 1)}
    tool = []
    for name in names:
        errors, failed, no_rule, lines = facts[name]
        if by_name[name][2] in (126, 127):
            tool.append((name, f"exit {by_name[name][2]}: a program that is not there or does not run"))
        tool += [(name, line) for line in lines]
        for target, line in no_rule:
            if added_paths.get(name) == target:
                continue
            if not (target.endswith(".vo") and os.path.isfile(os.path.join(tree, target[:-1]))):
                tool.append((name, line))
        if name in KEEP_GOING or name in added_paths:
            for target, line in failed.items():
                if target.endswith(".vo") and target[:-1] not in errors:
                    tool.append((name, f"{line} (its log holds no Rocq error located in {target[:-1]})"))
    errors_of = {project: dict(facts[project][0]) for project in KEEP_GOING}
    for name in added_paths:
        for path, message in facts[name][0].items():
            errors_of["test-suite"].setdefault(path, message)
    projects = {}
    for project, sources in PROJECTS:
        files = []
        for source in sources:
            listed = project_files(_read(os.path.join(tree, project, source), strict=True), f"{project}/{source}")
            files += [posixpath.normpath(posixpath.join(project, path)) for path in listed]
        if len(set(files)) != len(files):
            raise ValueError(f"the project files of {project} list a file twice")
        entries = {}
        for path in files:
            error = errors_of[project].get(path)
            if error is not None:
                entries[path] = {"state": "failed", "error": error}
            else:
                entries[path] = {"state": "compiled" if os.path.isfile(os.path.join(tree, path + "o")) else "blocked",
                                 "error": None}
        projects[project] = entries
    added = []
    for name, path in added_paths.items():
        source, exit_code = path[:-1], by_name[name][2]
        errors, _failed, no_rule, _lines = facts[name]
        itself = [line for target, line in no_rule if target == path]
        if not os.path.isfile(os.path.join(tree, source)):
            state, error = "missing", None
        elif source in errors:
            state, error = "failed", errors[source]
        elif exit_code == 0 and os.path.isfile(os.path.join(tree, path)):
            state, error = "compiled", None
        elif itself:
            state, error = "failed", f"{itself[0]} (not in test-suite/_RocqProject.in?)"[:TEXT_CHARS]
        else:
            state, error = "blocked", None
        added.append({"name": name, "target": path[len("test-suite/"):], "command": by_name[name][3],
                      "exit": exit_code, "state": state, "error": error})
    try:
        mk = makefile_checks(_read(os.path.join(tree, "test-suite", "Makefile"), strict=True))
    except (OSError, ValueError) as error:
        mk = {"refused": str(error)[:TEXT_CHARS]}
    doc = {
        "format": FORMAT, "commit": commit, "ocamlpath": ocamlpath, "ocamlpath_inherited": inherited,
        "added_tests": list(added_tests),
        "commands": {name: {"command": by_name[name][3], "exit": by_name[name][2]} for name in FIXED},
        "checks": [{"name": name, "command": by_name[name][3], "exit": by_name[name][2]} for name in checks],
        "added": added, "projects": projects, "makefile_checks": mk,
        "tool_errors": [{"command": name, "line": line[:TEXT_CHARS]} for name, line in tool[:TOOL_LINES]],
        "tool_errors_total": len(tool),
    }
    problem = inventory_problem(doc)
    if problem is not None:
        raise ValueError(f"the inventory written would be of another form: {problem}")
    return doc


def _whole(value):
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def _text(value):
    return isinstance(value, str) and bool(value)


def _entry_problem(entry, keys, states, what):
    if not isinstance(entry, dict) or set(entry) != keys:
        return f"{what} is not {', '.join(sorted(keys))}"
    if "exit" in keys and not _whole(entry["exit"]):
        return f"{what}'s exit is {entry['exit']!r}"
    if "state" in keys:
        if entry["state"] not in states:
            return f"{what}'s state is {entry['state']!r}"
        if (entry["state"] == "failed") != _text(entry["error"]) or not (entry["error"] is None or _text(entry["error"])):
            return f"{what} is {entry['state']} with the error {entry['error']!r}"
    return None


def inventory_problem(doc):
    """None when ``doc`` is an inventory of this file's form (module docstring), else the first difference: the one
    shape check of the writer (inventory) and of bench/k3.py's reader."""
    if not isinstance(doc, dict) or set(doc) != KEYS:
        return f"its keys are not {', '.join(sorted(KEYS))}"
    if not _whole(doc["format"]) or doc["format"] != FORMAT:
        return f"format {doc['format']!r}, not {FORMAT}"
    if not isinstance(doc["commit"], str) or not _COMMIT.fullmatch(doc["commit"]):
        return f"commit {doc['commit']!r} is not 40 lower-case hex"
    if not _text(doc["ocamlpath"]) or not (doc["ocamlpath_inherited"] is None or isinstance(doc["ocamlpath_inherited"], str)):
        return "no OCAMLPATH"
    added_tests = doc["added_tests"]
    if not isinstance(added_tests, list) or targets_refusal(added_tests) is not None:
        return f"added_tests {added_tests!r}: {targets_refusal(added_tests) if isinstance(added_tests, list) else 'not a list'}"
    commands = doc["commands"]
    if not isinstance(commands, dict) or set(commands) != set(FIXED):
        return f"commands are not {', '.join(FIXED)}"
    for name, entry in commands.items():
        problem = _entry_problem(entry, {"command", "exit"}, (), f"command {name}")
        if problem or not _text(entry["command"]):
            return problem or f"command {name} has no command text"
    if not isinstance(doc["checks"], list):
        return "checks is not a list"
    for index, entry in enumerate(doc["checks"], 1):
        problem = _entry_problem(entry, {"name", "command", "exit"}, (), f"check {index}")
        if problem or entry["name"] != f"check-{index}" or not _text(entry["command"]):
            return problem or f"check {index} is not check-{index} with its command"
    if not isinstance(doc["added"], list) or len(doc["added"]) != len(added_tests):
        return "added does not hold one entry for each of added_tests"
    for index, (entry, target) in enumerate(zip(doc["added"], added_tests), 1):
        problem = _entry_problem(entry, {"name", "target", "command", "exit", "state", "error"}, ADDED_STATES,
                                 f"added {index}")
        if problem or entry["name"] != f"added-{index}" or entry["target"] != target or not _text(entry["command"]):
            return problem or f"added {index} is not added-{index} of {target}"
    projects = doc["projects"]
    if not isinstance(projects, dict) or set(projects) != {project for project, _ in PROJECTS}:
        return f"projects are not {', '.join(project for project, _ in PROJECTS)}"
    for project, entries in projects.items():
        if not isinstance(entries, dict):
            return f"project {project} is not a map of files"
        for path, entry in entries.items():
            if not path.startswith(f"{project}/") or not path.endswith(".v"):
                return f"project {project} holds {path!r}"
            problem = _entry_problem(entry, {"state", "error"}, STATES, path)
            if problem:
                return problem
    mk = doc["makefile_checks"]
    if not (isinstance(mk, list) and all(_text(command) for command in mk)) and not (
            isinstance(mk, dict) and set(mk) == {"refused"} and _text(mk["refused"])):
        return "makefile_checks is neither a list of commands nor a refusal"
    lines, total = doc["tool_errors"], doc["tool_errors_total"]
    if not isinstance(lines, list) or len(lines) > TOOL_LINES or not _whole(total) or total < len(lines) or (
            total > len(lines) and len(lines) != TOOL_LINES):
        return "tool_errors and tool_errors_total do not agree"
    for entry in lines:
        if not isinstance(entry, dict) or set(entry) != {"command", "line"} or not all(_text(v) for v in entry.values()):
            return "a tool error is not a command and a line"
    return None


def dumps(doc):
    """The bytes of an inventory: JSON, keys sorted, one newline at the end (writer and k3.py's copies)."""
    return (json.dumps(doc, indent=1, sort_keys=True) + "\n").encode("utf-8")


def main(argv):
    parser = argparse.ArgumentParser(prog="k3-inventory.py")
    commands = parser.add_subparsers(dest="command", required=True)
    targets = commands.add_parser("targets")
    targets.add_argument("text")
    write = commands.add_parser("write")
    for name in ("--tree", "--logs", "--commit", "--ocamlpath", "--added-tests", "--out"):
        write.add_argument(name, required=True)
    write.add_argument("--inherited")
    args = parser.parse_args(argv)
    if args.command == "targets":
        why = targets_refusal(args.text.split())
        if why is not None:
            print(f"ADDED_TESTS: {why}; refusing")
            return 2
        return 0
    try:
        doc = inventory(args.tree, args.logs, args.commit, args.ocamlpath, args.inherited, args.added_tests.split())
        with open(args.out, "xb") as handle:
            handle.write(dumps(doc))
    except (OSError, ValueError) as error:
        print(f"k3 inventory refused: {error}")
        return 1
    states = {project: sum(1 for e in entries.values() if e["state"] == "compiled") for project, entries in doc["projects"].items()}
    print(f"k3 inventory {args.out}: compiled {states}, tool errors {doc['tool_errors_total']}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
K3PY
  python3 /scratch/k3-inventory.py targets -- "$ADDED_TESTS" || exit 2
elif [ "${ADDED_TESTS+set}" = set ]; then
  echo "ADDED_TESTS is given to a build without the test-suite; refusing"; exit 2
fi

phase() { echo "phase $1 $(date -u +%FT%TZ)"; }

cpu_usec() { awk '$1 == "usage_usec" {print $2}' /sys/fs/cgroup/cpu.stat 2>/dev/null; }

# k3 (Verification document v4; plan.md v25, T6; the architect's target set,
# dispatch://BET-2428/comment/38c670de-5bfb-492d-ac43-d1fc05db8500): these eight targets must build; erasure,
# erasure-plugin and the test-suite are built keep-going, and bench/k3.py compares their inventory BASE to head.
K3_REQUIRED="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin quotation"
# test-suite/Makefile's checks at F, each run alone in test-suite/ in this order: the recipe lines of `bugs` but its
# suite make, then `all`'s plugin-demo ($(MAKE) -C plugin-demo). test_render_build.py holds this list equal to F's
# Makefile read by the inventory helper's makefile_checks, which records each tree's own list for k3.py too.
K3_CHECKS=(
  "bash check_fail_messages.sh nested_positivity.v"
  "bash check_fail_messages.sh positivity_red.v"
  "bash check_fail_messages.sh template_partial.v"
  "bash check_fail_messages.sh prim_ops.v"
  "bash check_assumptions.sh prim_ops_instance.v"
  "bash check_fail_messages.sh coind_case.v"
  "bash check_fail_messages.sh eta_f1.v"
  "bash check_opaque_unreadable.sh"
  "make -C plugin-demo"
)

# k3_run NAME DIR COMMAND...: COMMAND run in the tree's DIR, its whole output in $K3/NAME.log, which starts with the
# OCAMLPATH it runs with and the command; its exit in K3_RC, in $K3/commands.tsv and in build.log. A command that
# fails does not stop k3_build.
k3_run() {
  local name=$1 dir=$2
  shift 2
  { echo "OCAMLPATH=$OCAMLPATH"; echo "+ cd $dir && $*"; } > "$K3/$name.log"
  ( cd "$TREE/$dir" && "$@" ) >> "$K3/$name.log" 2>&1
  K3_RC=$?
  printf '%s\t%s\t%s\t%s\n' "$name" "$dir" "$K3_RC" "$*" >> "$K3/commands.tsv"
  echo "k3 $name exit $K3_RC (log k3/$name.log)"
}

# k3_build: k3's commands in this tree after configure, then its inventory, in a subshell: the OCAMLPATH it exports
# ends with it, so install, pack, cmxs and smoke run as in the plain build. OCAMLPATH: this tree's template-rocq,
# safechecker-plugin/src and erasure-plugin/src, then the toolchain's inherited OCAMLPATH, set from that value alone.
# Returns 36 when the eight targets fail (nothing more runs), 37 when the inventory is not written.
k3_build() (
  K3=$OUT/k3 TREE=$SRC/metarocq
  mkdir -p "$K3" && : > "$K3/commands.tsv" || return 37
  inherited=() shown=unset
  if [ "${OCAMLPATH+set}" = set ]; then inherited=("--inherited=$OCAMLPATH") shown=$OCAMLPATH; fi
  export OCAMLPATH="$TREE/template-rocq/:$TREE/safechecker-plugin/src:$TREE/erasure-plugin/src:${OCAMLPATH-}"
  echo "k3 OCAMLPATH=$OCAMLPATH (inherited: $shown)"
  k3_run required . $TIMEV make -j"$JOBS" $K3_REQUIRED TIMED=1
  [ "$K3_RC" = 0 ] || return 36
  k3_run erasure . make -k -j"$JOBS" -C erasure TIMED=1
  k3_run erasure-plugin . make -k -j"$JOBS" -C erasure-plugin TIMED=1
  k3_run test-suite-makefile . make -C test-suite Makefile.rocq
  k3_run test-suite . make -k -j"$JOBS" -C test-suite -f Makefile.rocq TIMED=1
  i=0
  for check in "${K3_CHECKS[@]}"; do
    i=$((i + 1))
    k3_run "check-$i" test-suite $check
  done
  i=0
  for target in $ADDED_TESTS; do
    i=$((i + 1))
    k3_run "added-$i" . make -C test-suite -f Makefile.rocq TIMED=1 "$target"
  done
  python3 /scratch/k3-inventory.py write --tree="$TREE" --logs="$K3" --commit="$COMMIT" --ocamlpath="$OCAMLPATH" \
    "${inherited[@]}" --added-tests="$ADDED_TESTS" --out="$OUT/k3-inventory.json" || return 37
)

main() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT patch=$PATCH image_digest=$IMAGE_DIGEST jobs=$JOBS"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
  echo "cgroup memory.max=$(cat /sys/fs/cgroup/memory.max 2>/dev/null) cpu.max=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null) nproc=$(nproc)"
  start_s=$(date +%s); start_cpu=$(cpu_usec)

  phase inputs
  while read -r sha name; do
    [ -n "$name" ] || continue
    python3 /scratch/gcs.py get "$IN/$name" "/scratch/in/$name" || { echo "download $name failed"; return 10; }
    echo "$sha  /scratch/in/$name" | sha256sum -c - || return 11
  done <<< "$INPUTS"
  tar -xzf "/scratch/in/metarocq-$COMMIT.tar.gz" -C "$SRC" || return 12

  phase env
  export OPAMROOT=/opt/opam-root
  eval "$(opam env --root=/opt/opam-root --switch=harness --set-switch)" || return 13
  export COQBIN=/opt/opam-root/harness/bin/ PATH=/opt/opam-root/harness/bin:$PATH COQEXTRAFLAGS='-native-compiler no'
  {
    echo "rocq --version:"; rocq --version
    echo "rocq c -where: $(rocq c -where)"
    echo "ocamlfind ocamlopt -version: $(ocamlfind ocamlopt -version)"
    echo "dune: $(command -v dune) $(dune --version 2>&1)"
    echo "git: $(git --version 2>&1)"
    echo "python3: $(python3 --version 2>&1)"
    echo "/etc/bet-toolchain-fingerprint.json:"; cat /etc/bet-toolchain-fingerprint.json 2>&1
  } 2>&1 | tee "$OUT/host-facts.txt"
  COQLIB=$(rocq c -where)
  if [ "$WITH_TEST_SUITE" = 1 ] && ! command time -f '' true > /dev/null 2>&1; then
    echo "TIMED=1 needs GNU time: rocq makefile times each file with 'command time -f'"; return 35
  fi

  phase deps-check
  find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*' > "$OUT/deps-find.txt" 2>&1
  echo "find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*': $(wc -l < "$OUT/deps-find.txt") paths"
  head -40 "$OUT/deps-find.txt"
  need_extlib=1; grep -q '/user-contrib/ExtLib$' "$OUT/deps-find.txt" && need_extlib=0
  need_eq=1; grep -q '/user-contrib/Equations$' "$OUT/deps-find.txt" && need_eq=0
  echo "need_extlib=$need_extlib need_equations=$need_eq (COQLIB $COQLIB)"

  phase snapshot
  find /opt/opam-root -xdev -printf '%y %p\n' | LC_ALL=C sort > "$OUT/before.lst"
  touch /scratch/stamp; sleep 1

  if [ "$need_extlib" = 1 ]; then
    phase extlib
    tar -xzf /scratch/in/ext-lib-*.tar.gz -C "$SRC" || return 20
    ( cd "$SRC/extlib" && make -j"$JOBS" theories && make install ) || return 21
  fi
  if [ "$need_eq" = 1 ]; then
    phase equations
    tar -xzf /scratch/in/equations-*.tar.gz -C "$SRC" || return 22
    ( cd "$SRC/equations" && ./configure.sh && make -j"$JOBS" && dune install rocq-equations --prefix=/opt/opam-root/harness ) || return 23
  fi

  phase patch
  cd "$SRC/metarocq" || return 30
  if [ "$PATCH" != none ]; then
    git apply --check -v "/scratch/in/$PATCH" && git apply -v "/scratch/in/$PATCH" || return 31
  fi

  phase configure
  ./configure.sh local || return 32

  phase compile
  TIMEV=; [ -x /usr/bin/time ] && TIMEV="/usr/bin/time -v"
  if [ "$WITH_TEST_SUITE" = 1 ]; then
    # k3's build of this tree (k3_build above): the eight targets, then the keep-going builds and the inventory. The
    # install loop below keeps the seven TARGETS. TIMED=1 prints each file's time.
    k3_build || return $?
  else
    $TIMEV make -j"$JOBS" $TARGETS || return 33
  fi

  phase install
  for d in $TARGETS; do
    make -C "$d" install || { echo "install $d failed"; return 34; }
  done

  phase pack
  find /opt/opam-root -xdev -printf '%y %p\n' | LC_ALL=C sort > "$OUT/after.lst"
  LC_ALL=C comm -13 "$OUT/before.lst" "$OUT/after.lst" > "$OUT/added.lst"
  cut -d' ' -f2- "$OUT/added.lst" | LC_ALL=C sort > /scratch/added.paths
  find /opt/opam-root -xdev -newer /scratch/stamp ! -type d -printf '%p\n' | LC_ALL=C sort > /scratch/newer.paths
  LC_ALL=C comm -23 /scratch/newer.paths /scratch/added.paths > "$OUT/modified.lst"
  echo "added entries: $(wc -l < "$OUT/added.lst") (by type: $(cut -c1 "$OUT/added.lst" | sort | uniq -c | tr '\n' ' '))"
  echo "pre-existing files changed by the install: $(wc -l < "$OUT/modified.lst")"; head -20 "$OUT/modified.lst"
  echo "added top-level dirs:"; sed 's|^/opt/opam-root/harness/||' /scratch/added.paths | cut -d/ -f1-3 | sort | uniq -c | sort -rn | head -20
  cat /scratch/added.paths "$OUT/modified.lst" | sed 's|^/||' > /scratch/pack.paths
  tar -C / --no-recursion -czf /scratch/metarocq.tar.gz -T /scratch/pack.paths || return 40
  ( cd /scratch && sha256sum metarocq.tar.gz ) > "$OUT/metarocq.tar.gz.sha256"
  echo "tarball: $(stat -c %s /scratch/metarocq.tar.gz) bytes, $(tar -tzf /scratch/metarocq.tar.gz | wc -l) members, sha256 $(cut -d' ' -f1 "$OUT/metarocq.tar.gz.sha256")"

  phase cmxs
  grep '/metarocq_safechecker_plugin\.cmxs$' /scratch/added.paths | while read -r p; do sha256sum "$p"; done > "$OUT/cmxs.txt"
  cat "$OUT/cmxs.txt"
  pkg=$(ocamlfind query rocq-metarocq-safechecker.plugin 2>/dev/null || true)
  CMXS=
  [ -n "$pkg" ] && [ -f "$pkg/metarocq_safechecker_plugin.cmxs" ] && CMXS="$pkg/metarocq_safechecker_plugin.cmxs"
  [ -n "$CMXS" ] || CMXS=$(head -1 "$OUT/cmxs.txt" | awk '{print $2}')
  echo "ocamlfind query rocq-metarocq-safechecker.plugin: ${pkg:-none}; cmxs for build.json: ${CMXS:-none}"
  [ -n "$CMXS" ] || return 41

  phase smoke
  mkdir -p /scratch/smoke && cd /scratch/smoke || return 50
  printf '%s\n' 'From MetaRocq.SafeCheckerPlugin Require Import Loader.' 'Definition two := 2.' 'MetaRocq SafeCheck two.' > smoke.v
  rocq compile -native-compiler no smoke.v > "$OUT/smoke.out" 2>&1; smoke_rc=$?
  echo "$smoke_rc" > "$OUT/smoke.exit"
  echo "smoke.v:"; cat smoke.v; echo "smoke output:"; cat "$OUT/smoke.out"; echo "smoke exit $smoke_rc"

  phase record
  patch_sha=none
  [ "$PATCH" != none ] && patch_sha=$(sha256sum "/scratch/in/$PATCH" | cut -d' ' -f1)
  python3 /scratch/in/build_record.py --checker "$CHECKER" --commit "$COMMIT" --patch-sha256 "$patch_sha" \
    --host-image-digest "$IMAGE_DIGEST" --cmxs "$CMXS" --targets "${TARGETS// /,}" --tarball metarocq.tar.gz \
    --out "$OUT/build.json" || return 51
  cat "$OUT/build.json"; echo

  phase measure
  end_s=$(date +%s); end_cpu=$(cpu_usec)
  {
    echo "wall_seconds $((end_s - start_s))"
    echo "cpu_seconds $(( (end_cpu - start_cpu) / 1000000 ))"
    echo "mean_cores $(awk -v c=$((end_cpu - start_cpu)) -v w=$((end_s - start_s)) 'BEGIN {printf "%.2f", c / 1e6 / w}')"
    echo "memory_peak_bytes $(cat /sys/fs/cgroup/memory.peak 2>/dev/null)"
    echo "memory_max $(cat /sys/fs/cgroup/memory.max 2>/dev/null)"
    echo "scratch_du $(du -sb /scratch 2>/dev/null | cut -f1)"
    echo "src_du $(du -sb "$SRC" 2>/dev/null | cut -f1)"
    echo "added_file_bytes $(grep '^f ' "$OUT/added.lst" | cut -d' ' -f2- | tr '\n' '\0' | du -cb --files0-from=- 2>/dev/null | tail -1 | cut -f1)"
    echo "opam_root_du $(du -sb /opt/opam-root 2>/dev/null | cut -f1)"
    df -B1 /scratch / 2>/dev/null
  } | tee "$OUT/measure.txt"

  [ "$smoke_rc" = 0 ] || { echo "smoke compile exit $smoke_rc"; return 60; }
  grep -q 'Environment is well-formed' "$OUT/smoke.out" || { echo "smoke output lacks 'Environment is well-formed'"; return 61; }
  touch "$OUT/ok"
  phase built
}

# The pod's work, which reports_run runs in the background beside the beat loop: BET-1402's done check, main and
# uploads.
work() {
  # A build whose build.json is uploaded is done (build.json is the last object written).
  python3 /scratch/gcs.py exists "$DEST/build.json"; rc=$?
  case $rc in
    0) echo "already built: $DEST/build.json"; exit 0 ;;
    1) ;;
    *) echo "cannot read $DEST (rc $rc); refusing"; exit 3 ;;
  esac

  ( main ) 2>&1 | tee -a "$OUT/build.log"; rc=${PIPESTATUS[0]}
  echo "main exit $rc"
  echo "$rc" > "$OUT/build.exit"
  [ "$PATCH" != none ] && cp "/scratch/in/$PATCH" "$OUT/" 2>/dev/null
  # The extracted OCaml that the plugin was built from, kept on success and on failure.
  if [ -d "$SRC/metarocq/safechecker-plugin/src" ]; then
    tar -czf "$OUT/extracted-src.tar.gz" -C "$SRC/metarocq/safechecker-plugin" src \
      || { echo "the tar of safechecker-plugin/src failed"; rm -f "$OUT/extracted-src.tar.gz"; }
  else
    echo "no $SRC/metarocq/safechecker-plugin/src: no extracted-src.tar.gz"
  fi
  put() { python3 /scratch/gcs.py put "$1" "$2"; }
  if [ "$rc" = 0 ] && [ -f "$OUT/ok" ]; then
    phase upload
    [ -f "$OUT/extracted-src.tar.gz" ] || { echo "extracted-src.tar.gz was not made"; exit 4; }
    put /scratch/metarocq.tar.gz "$DEST/metarocq.tar.gz" || exit 4
    for f in metarocq.tar.gz.sha256 build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt added.lst modified.lst cmxs.txt measure.txt extracted-src.tar.gz $([ "$PATCH" != none ] && echo "$PATCH"); do
      put "$OUT/$f" "$DEST/$f" || exit 4
    done
    if [ "$WITH_TEST_SUITE" = 1 ]; then
      put "$OUT/k3-inventory.json" "$DEST/k3-inventory.json" || exit 4
      for f in "$OUT"/k3/*; do
        put "$f" "$DEST/k3/${f##*/}" || exit 4
      done
    fi
    put "$OUT/build.json" "$DEST/build.json" || exit 4
    phase done
    exit 0
  fi
  phase upload-failed
  for f in build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt cmxs.txt measure.txt extracted-src.tar.gz; do
    [ -f "$OUT/$f" ] && put "$OUT/$f" "$DEST/failed/$HOSTNAME/$f"
  done
  if [ "$WITH_TEST_SUITE" = 1 ]; then
    [ -f "$OUT/k3-inventory.json" ] && put "$OUT/k3-inventory.json" "$DEST/failed/$HOSTNAME/k3-inventory.json"
    for f in "$OUT"/k3/*; do
      [ -f "$f" ] && put "$f" "$DEST/failed/$HOSTNAME/k3/${f##*/}"
    done
  fi
  exit "$rc"
}

reports_begin
reports_run work
