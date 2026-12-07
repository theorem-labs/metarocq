"""Tests of ``k3.py``: check k3 of Verification document v4 (plan.md v25, T6 and 5.8), one case per rule-table row.

Inputs as production makes them. Each inventory is written by build.sh's own ``k3_build`` (its text, run by bash) and
its inventory helper (the staged k3_inventory.py module, run with python3), over a tree of F's real files (``git archive`` of F); only
``make`` and the check scripts are fakes (bash functions), which print logs in the forms GNU make and Rocq print and
create the ``.vo`` files a compile makes. F's two erasure errors are F's real ones, copied from workbench
``da8f74685bed``'s ``base/log.txt`` (``make -j16 all`` at F on H1, 2026-12-06, lines 36353-38295); the other outcomes
of F's keep-going builds are constructed (no k3 build has run yet) and named so. The audit's diffs are git's own, of
commits made in a temporary repository from F's real files, and its reader is also run over every ``.v`` file of F.
No test runs make, Rocq, a bucket or a cluster.
"""

from __future__ import annotations

import io
import json
import os
import re
import shlex
import subprocess
import sys
import tarfile
from pathlib import Path

import pytest

import k3
import k3_inventory as H
import x4_record as xr

F = "66799c56d6f73adcaef876c1328b96e2180c5837"
#: A constructed head commit: no head build has run yet.
HEAD = "1" * 40
BENCH = Path(k3.__file__).resolve().parent
REPO = BENCH.parent
GUARD = BENCH / "fixtures" / "record" / "guard-axioms"
SCRIPT = (BENCH / "build" / "build.sh").read_text(encoding="utf-8")
#: A constructed inherited toolchain OCAMLPATH (H1's real one is read by the first k3 build).
INHERITED = "/opt/opam-root/harness/lib"


def git(*args: str, cwd: Path = REPO) -> bytes:
    """git with no system, global or GIT_* configuration of the caller, and a fixed author and date."""
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_AUTHOR_NAME="k3", GIT_COMMITTER_NAME="k3",
               GIT_AUTHOR_EMAIL="k3@test.invalid", GIT_COMMITTER_EMAIL="k3@test.invalid",
               GIT_AUTHOR_DATE="2026-12-06T00:00:00Z", GIT_COMMITTER_DATE="2026-12-06T00:00:00Z")
    done = subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, timeout=120, stdin=subprocess.DEVNULL,
                          env=env)
    assert done.returncode == 0, done.stderr
    return done.stdout


def _f_files() -> dict[str, bytes]:
    with tarfile.open(fileobj=io.BytesIO(git("archive", "--format=tar", F))) as tar:
        return {member.name: tar.extractfile(member).read() for member in tar.getmembers() if member.isfile()}


F_FILES = _f_files()


def f_text(path: str) -> str:
    return F_FILES[path].decode("utf-8")


def _bash_array(name: str) -> list[str]:
    start = SCRIPT.index(f"{name}=(\n")
    block = SCRIPT[start : SCRIPT.index("\n)\n", start) + 3]
    done = subprocess.run(["bash", "-c", block + f'printf "%s\\n" "${{{name}[@]}}"'], capture_output=True, text=True,
                          timeout=30, stdin=subprocess.DEVNULL)
    assert done.returncode == 0, done.stderr
    return done.stdout.splitlines()


K3_CHECKS = _bash_array("K3_CHECKS")
K3_REQUIRED = re.search(r'^K3_REQUIRED="([^"]+)"$', SCRIPT, re.M)[1]
REQUIRED = f"make -j16 {K3_REQUIRED} TIMED=1"
ERASURE = "make -k -j16 -C erasure TIMED=1"
ERASURE_PLUGIN = "make -k -j16 -C erasure-plugin TIMED=1"
SUITE_MAKEFILE = "make -C test-suite Makefile.rocq"
SUITE = "make -k -j16 -C test-suite -f Makefile.rocq TIMED=1"
PLUGIN_DEMO = "make -C plugin-demo"


def added_command(target: str) -> str:
    return f"make -C test-suite -f Makefile.rocq TIMED=1 {target}"


def listed(project: str, files: dict[str, bytes] = F_FILES) -> list[str]:
    """The .v files a project's files list (the test's own reading: lines ending .v, not comments or options)."""
    sources = ("_RocqProject.in", "_PluginProject.in") if project == "erasure-plugin" else ("_RocqProject.in",)
    out = []
    for source in sources:
        for line in files[f"{project}/{source}"].decode("utf-8").splitlines():
            line = line.strip()
            if line.endswith(".v") and not line.startswith(("#", "-")):
                out.append(f"{project}/{line}")
    return out


#: F's two erasure failures, as F's real log prints them.
ERASURE_FAILED = {"erasure/theories/ERemoveParams.v": "In environment",
                  "erasure/theories/ErasureFunction.v": "The reference erase_elim was not found in the current environment."}
#: Constructed: two erasure files that need ErasureFunction, left blocked at F in these trees.
ERASURE_BLOCKED = ("erasure/theories/ErasureFunctionProperties.v", "erasure/theories/Typed/Erasure.v")
#: The test-suite files of F that require MetaRocq.ErasurePlugin (blocked at F: erasure-plugin is not built).
SUITE_BLOCKED = ("test-suite/erasure_live_test.v", "test-suite/erasure_test.v")
ERASURE_LOG = """make: Entering directory '{tree}/erasure'
make[1]: Entering directory '{tree}/erasure'
ROCQ compile theories/EAst.v
theories/EAst.vo (real: 1.03, user: 0.83, sys: 0.19, mem: 512000 ko)
File "./theories/ErasureFunction.v", line 7, characters 0-523:
Warning:
New coercion path [weaken_env_prop_full_to_strictly_on_decls;
[ambiguous-paths,coercions,default]
File "./theories/ERemoveParams.v", line 605, characters 24-25:
Error:
In environment
Σ : GlobalContextMap.t
The term "P" has type "list term → term → term → Prop"
while it is expected to have type "GlobalContextMap.t".

Command exited with non-zero status 1
theories/ERemoveParams.vo (real: 17.31, user: 15.79, sys: 1.08, mem: 922972 ko)
make[2]: *** [Makefile.erasure:815: theories/ERemoveParams.vo] Error 1
make[2]: *** [theories/ERemoveParams.vo] Deleting file 'theories/ERemoveParams.glob'
File "./theories/ErasureFunction.v", line 1162, characters 10-20:
Error: The reference erase_elim was not found in the current environment.
Did you mean erase_prim or erase_fix?

Command exited with non-zero status 1
theories/ErasureFunction.vo (real: 63.10, user: 59.77, sys: 2.92, mem: 1763580 ko)
make[2]: *** [Makefile.erasure:815: theories/ErasureFunction.vo] Error 1
make[2]: *** [theories/ErasureFunction.vo] Deleting file 'theories/ErasureFunction.glob'
make[2]: Target 'all' not remade because of errors.
make[1]: *** [Makefile.erasure:411: all] Error 2
make[1]: Leaving directory '{tree}/erasure'
make: *** [Makefile:11: theory] Error 2
make: Leaving directory '{tree}/erasure'
"""
#: Constructed in GNU make's form: erasure-plugin's theories need ErasureFunction.vo, which nothing builds there.
PLUGIN_LOG = """make: Entering directory '{tree}/erasure-plugin'
make[1]: Entering directory '{tree}/erasure-plugin'
make[2]: *** No rule to make target '../erasure/theories/ErasureFunction.vo', needed by 'theories/ETransform.vo'.
make[2]: Target 'all' not remade because of errors.
make[1]: Leaving directory '{tree}/erasure-plugin'
make: *** [Makefile:20: theory] Error 2
make: Leaving directory '{tree}/erasure-plugin'
"""
SUITE_LOG = """make: Entering directory '{tree}/test-suite'
make[1]: *** No rule to make target '../erasure-plugin/theories/Loader.vo', needed by 'erasure_live_test.vo'.
make[1]: *** No rule to make target '../erasure-plugin/theories/Loader.vo', needed by 'erasure_test.vo'.
make[1]: Target 'all' not remade because of errors.
make: Leaving directory '{tree}/test-suite'
"""
#: Constructed: plugin-demo fails at F in these trees (a Rocq error: the check fails, nothing is a tool error).
PLUGIN_DEMO_LOG = """make: Entering directory '{tree}/test-suite/plugin-demo'
File "./theories/Lens.v", line 3, characters 0-44:
Error: The reference lens was not found in the current environment.
make[1]: *** [Makefile.rocq:839: theories/Lens.vo] Error 1
make: Leaving directory '{tree}/test-suite/plugin-demo'
"""


def entry(exit_code: int, log: str, files=()) -> dict:
    return {"exit": exit_code, "log": log, "files": [f"{path}o" for path in files]}


def f_scenario(tree: Path) -> dict:
    """The fake make's and checks' answers for an F-like tree (module docstring)."""
    erasure = [p for p in listed("erasure") if p not in ERASURE_FAILED and p not in ERASURE_BLOCKED]
    suite = [p for p in listed("test-suite") if p not in SUITE_BLOCKED]
    scenario = {
        REQUIRED: entry(0, "ROCQ compile theories/All_Forall.v\n"),
        ERASURE: entry(2, ERASURE_LOG.format(tree=tree), erasure),
        ERASURE_PLUGIN: entry(2, PLUGIN_LOG.format(tree=tree)),
        SUITE_MAKEFILE: entry(0, "rocq makefile -f _RocqProject -o Makefile.rocq\n"),
        SUITE: entry(2, SUITE_LOG.format(tree=tree), suite),
    }
    for check in K3_CHECKS:
        scenario[check] = entry(0, f"ok: {check}\n")
    scenario[PLUGIN_DEMO] = entry(2, PLUGIN_DEMO_LOG.format(tree=tree))
    return scenario


FAKES = r"""
k3_fake() {
  local key
  key=$(printf '%s' "$*" | tr -c 'A-Za-z0-9' '_')
  printf '%s\n' "$*" >> "$FAKE/calls"
  [ -f "$FAKE/$key.exit" ] || { echo "fake: no answer for: $*"; return 97; }
  while IFS= read -r f; do
    [ -n "$f" ] && mkdir -p "$(dirname "$TREE/$f")" && : > "$TREE/$f"
  done < "$FAKE/$key.files"
  cat "$FAKE/$key.log"
  return "$(cat "$FAKE/$key.exit")"
}
make() { k3_fake make "$@"; }
bash() { k3_fake bash "$@"; }
"""


def k3_definitions(helper: Path) -> str:
    """build.sh's k3 definitions (K3_REQUIRED, K3_CHECKS, k3_run, k3_build), the helper's path made ``helper``."""
    text = SCRIPT[SCRIPT.index('K3_REQUIRED="') : SCRIPT.index("\nmain() {")]
    assert text.count("/scratch/k3-inventory.py") == 1
    return text.replace("/scratch/k3-inventory.py", str(helper))


class Tree:
    """One tree of a k3 build: F's erasure/, erasure-plugin/ and test-suite/ files, ``edits`` applied (path to bytes, or
    None to delete), below ``root``/src/metarocq, and the fakes' answers (``scenario``, F-like unless changed)."""

    def __init__(self, root: Path, edits: dict | None = None):
        self.root, self.tree = root, root / "src" / "metarocq"
        for name, data in F_FILES.items():
            if name.split("/")[0] in ("erasure", "erasure-plugin", "test-suite"):
                (self.tree / name).parent.mkdir(parents=True, exist_ok=True)
                (self.tree / name).write_bytes(data)
        for name, data in (edits or {}).items():
            if data is None:
                (self.tree / name).unlink()
            else:
                (self.tree / name).parent.mkdir(parents=True, exist_ok=True)
                (self.tree / name).write_bytes(data)
        self.scenario = f_scenario(self.tree)

    def run(self, *, commit: str = F, added: tuple[str, ...] = (), inherited: str | None = INHERITED):
        """build.sh's k3_build in bash over this tree: (its rc, its output, the calls made, the inventory or None)."""
        fake, out = self.root / "fake", self.root / "out"
        fake.mkdir()
        out.mkdir()
        for command, answer in self.scenario.items():
            key = re.sub(r"[^A-Za-z0-9]", "_", command)
            (fake / f"{key}.exit").write_text(str(answer["exit"]))
            (fake / f"{key}.log").write_text(answer["log"], encoding="utf-8")
            (fake / f"{key}.files").write_text("".join(f"{path}\n" for path in answer["files"]))
        helper = self.root / "k3-inventory.py"
        helper.write_bytes(Path(H.__file__).read_bytes())
        q = shlex.quote
        program = (
            "set -uo pipefail\n" + FAKES + k3_definitions(helper) + "\n"
            f"OUT={q(str(out))} SRC={q(str(self.root / 'src'))} COMMIT={commit} JOBS=16 TIMEV= "
            f"ADDED_TESTS={q(' '.join(added))} FAKE={q(str(fake))}\n"
            + (f"export OCAMLPATH={q(inherited)}\n" if inherited is not None else "unset OCAMLPATH\n")
            + 'k3_build\necho "k3_build rc $?"\necho "OCAMLPATH after: ${OCAMLPATH-unset}"\n'
        )
        done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=120,
                              stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
        assert done.stderr == "", done.stderr
        rc = int(re.search(r"^k3_build rc (\d+)$", done.stdout, re.M)[1])
        calls = (fake / "calls").read_text().splitlines() if (fake / "calls").exists() else []
        inventory = out / "k3-inventory.json"
        return rc, done.stdout, calls, (inventory.read_bytes() if inventory.exists() else None)


def build(tmp_path: Path, name: str, *, edits=None, change=None, commit: str = F, added=(), inherited=INHERITED):
    """The inventory of one k3 build (``change(tree)`` alters the fakes' answers first); it must be written."""
    tree = Tree(tmp_path / name, edits)
    if change is not None:
        change(tree)
    rc, output, _calls, inventory = tree.run(commit=commit, added=tuple(added), inherited=inherited)
    assert (rc, inventory is not None) == (0, True), output
    return inventory


@pytest.fixture(scope="module")
def base(tmp_path_factory) -> bytes:
    """The BASE inventory: an F-like tree at F."""
    return build(tmp_path_factory.mktemp("k3-base"), "base")


def doc(inventory: bytes) -> dict:
    return json.loads(inventory)


def compare(base_inventory, head_inventory, added=(), *, base_commit=F, head_commit=HEAD) -> k3.BuildComparison:
    return k3.compare_builds(base_inventory, head_inventory, list(added), base_commit=base_commit,
                             head_commit=head_commit)


def edited(inventory: bytes, change) -> bytes:
    """A copy of a real inventory with ``change(document)`` applied, written by the helper's serializer: for an
    inventory the writer never writes (it writes none when the eight targets fail)."""
    document = doc(inventory)
    change(document)
    return H.dumps(document)


def suite_with(*names: str) -> bytes:
    """F's test-suite/_RocqProject.in with ``names`` added (a change that adds tests)."""
    return F_FILES["test-suite/_RocqProject.in"] + "".join(f"{name}\n" for name in names).encode()


NEW_TEST = b"From MetaRocq.SafeCheckerPlugin Require Import Loader.\nDefinition two := 2.\nMetaRocq SafeCheck two.\n"


def compile_added(*targets):
    """The fakes' answers for added targets that compile (the keep-going run compiled them; make has nothing to do)."""
    def change(tree: Tree) -> None:
        tree.scenario[SUITE]["files"] += [f"test-suite/{target}" for target in targets]
        for target in targets:
            tree.scenario[added_command(target)] = {"exit": 0, "log": f"make: '{target}' is up to date.\n", "files": []}
    return change


# --- the inventory, as build.sh's k3_build and its helper write it ---------------------------------------------------


def test_inventory_of_an_f_like_tree(base):
    inventory = doc(base)
    assert inventory["format"] == 1 and inventory["commit"] == F
    assert inventory["ocamlpath_inherited"] == INHERITED
    assert inventory["added_tests"] == [] and inventory["added"] == []
    assert {name: entry["exit"] for name, entry in inventory["commands"].items()} == {
        "required": 0, "erasure": 2, "erasure-plugin": 2, "test-suite-makefile": 0, "test-suite": 2}
    assert inventory["commands"]["erasure"]["command"] == ERASURE
    assert [(c["name"], c["command"], c["exit"]) for c in inventory["checks"]] == [
        (f"check-{i}", check, 2 if check == PLUGIN_DEMO else 0) for i, check in enumerate(K3_CHECKS, 1)]
    expected = {}
    for project, failed, blocked in (("erasure", ERASURE_FAILED, ERASURE_BLOCKED), ("erasure-plugin", {}, ()),
                                     ("test-suite", {}, SUITE_BLOCKED)):
        expected[project] = {
            path: ({"state": "failed", "error": failed[path]} if path in failed else
                   {"state": "blocked", "error": None} if path in blocked or project == "erasure-plugin" else
                   {"state": "compiled", "error": None})
            for path in listed(project)}
    assert inventory["projects"] == expected
    assert len(expected["erasure"]) == 62 and len(expected["erasure-plugin"]) == 5 and len(expected["test-suite"]) == 69
    assert inventory["makefile_checks"] == K3_CHECKS
    # The No rule lines of erasure-plugin and the test-suite name .vo files whose sources exist: blocks, not tool errors.
    assert (inventory["tool_errors"], inventory["tool_errors_total"]) == ([], 0)


def test_suite_blocked_are_fs_files_that_require_the_erasure_plugin():
    requiring = {path for path in listed("test-suite") if "MetaRocq.ErasurePlugin" in f_text(path)}
    assert requiring == set(SUITE_BLOCKED)


def test_ocamlpath_of_every_log_and_of_the_inventory(tmp_path):
    tree = Tree(tmp_path / "t")
    rc, output, calls, inventory = tree.run()
    root = tree.tree
    exported = f"{root}/template-rocq/:{root}/safechecker-plugin/src:{root}/erasure-plugin/src:{INHERITED}"
    assert rc == 0 and doc(inventory)["ocamlpath"] == exported
    assert f"k3 OCAMLPATH={exported} (inherited: {INHERITED})" in output.splitlines()
    for log in sorted((tmp_path / "t" / "out" / "k3").glob("*.log")):
        assert log.read_text(encoding="utf-8").splitlines()[0] == f"OCAMLPATH={exported}", log
    # The export ends with k3_build's subshell: install, pack, cmxs and smoke run with the inherited value.
    assert output.splitlines()[-1] == f"OCAMLPATH after: {INHERITED}"
    assert calls == [REQUIRED, ERASURE, ERASURE_PLUGIN, SUITE_MAKEFILE, SUITE, *K3_CHECKS]


def test_ocamlpath_inherited_unset(tmp_path):
    tree = Tree(tmp_path / "t")
    rc, output, _calls, inventory = tree.run(inherited=None)
    root = tree.tree
    assert rc == 0
    assert (doc(inventory)["ocamlpath"], doc(inventory)["ocamlpath_inherited"]) == (
        f"{root}/template-rocq/:{root}/safechecker-plugin/src:{root}/erasure-plugin/src:", None)
    assert output.splitlines()[-1] == "OCAMLPATH after: unset"


def test_eight_targets_failing_return_36_and_nothing_more_runs(tmp_path):
    tree = Tree(tmp_path / "t")
    tree.scenario[REQUIRED] = entry(2, "make: *** [Makefile:150: safechecker] Error 2\n")
    rc, _output, calls, inventory = tree.run()
    assert (rc, calls, inventory) == (36, [REQUIRED], None)
    assert (tmp_path / "t" / "out" / "k3" / "required.log").read_text().splitlines()[-1] == (
        "make: *** [Makefile:150: safechecker] Error 2")


def test_an_inventory_not_written_returns_37(tmp_path):
    tree = Tree(tmp_path / "t", {"test-suite/_RocqProject.in": None})
    rc, output, _calls, inventory = tree.run()
    assert (rc, inventory) == (37, None)
    assert "k3 inventory refused: [Errno 2] No such file or directory" in output


@pytest.mark.parametrize(
    "where, change, lines",
    [
        ("missing library", lambda t: t.scenario[SUITE].update(
            log=t.scenario[SUITE]["log"] + 'File "./bug1.v", line 1, characters 0-38:\nError: Cannot find a physical '
            "path bound to logical path Stdlib.\nmake[1]: *** [Makefile.rocq:839: bug1.vo] Error 1\n",
            files=[f for f in t.scenario[SUITE]["files"] if f != "test-suite/bug1.vo"]),
         [("test-suite", "Error: Cannot find a physical path bound to logical path Stdlib.")]),
        ("findlib", lambda t: t.scenario[ERASURE_PLUGIN].update(
            log="Error:\nFindlib error: rocq-metarocq-erasure.plugin not found in: /opt/opam-root/harness/lib\n"),
         [("erasure-plugin", "Findlib error: rocq-metarocq-erasure.plugin not found in: /opt/opam-root/harness/lib")]),
        ("coqdep", lambda t: t.scenario[SUITE].update(
            log="*** Warning: in file bug5.v, library Stdlib.Lists.List is required and has not been found in the "
                "loadpath!\n"),
         [("test-suite", "*** Warning: in file bug5.v, library Stdlib.Lists.List is required and has not been found in "
                         "the loadpath!")]),
        ("exit 127", lambda t: t.scenario[K3_CHECKS[0]].update(
            exit=127, log="bash: check_fail_messages.sh: No such file or directory\n"),
         [("check-1", "exit 127: a program that is not there or does not run"),
          ("check-1", "bash: check_fail_messages.sh: No such file or directory")]),
        ("make cannot run rocq", lambda t: t.scenario[ERASURE].update(log="make[2]: rocq: No such file or directory\n"),
         [("erasure", "make[2]: rocq: No such file or directory")]),
        ("no Rocq error", lambda t: t.scenario[ERASURE].update(
            log=t.scenario[ERASURE]["log"] + "make[2]: *** [Makefile.erasure:815: theories/EAst.vo] Killed\n",
            files=[f for f in t.scenario[ERASURE]["files"] if f != "erasure/theories/EAst.vo"]),
         [("erasure", "make[2]: *** [Makefile.erasure:815: theories/EAst.vo] Killed (its log holds no Rocq error "
                      "located in erasure/theories/EAst.v)")]),
        ("no rule, not a .vo", lambda t: t.scenario[SUITE_MAKEFILE].update(
            exit=2, log="make: *** No rule to make target '_RocqProject.in', needed by '_RocqProject'.  Stop.\n"),
         [("test-suite-makefile", "make: *** No rule to make target '_RocqProject.in', needed by '_RocqProject'.  Stop.")]),
        ("no rule, no source", lambda t: t.scenario[SUITE].update(
            log="make[1]: *** No rule to make target '../erasure/theories/EGone.vo', needed by 'bug1.vo'.\n"),
         [("test-suite", "make[1]: *** No rule to make target '../erasure/theories/EGone.vo', needed by 'bug1.vo'.")]),
    ],
    ids=lambda value: value if isinstance(value, str) else None,
)
def test_tool_configuration_and_missing_package_errors(tmp_path, where, change, lines):
    inventory = doc(build(tmp_path, "t", change=change))
    assert [(e["command"], e["line"]) for e in inventory["tool_errors"]] == lines
    assert inventory["tool_errors_total"] == len(lines)


def test_a_make_level_with_no_entering_line_reads_paths_where_its_parent_entered(tmp_path):
    """make -C plugin-demo prints its own Entering line; its sub-make (make[1]) prints none here and runs in
    test-suite/plugin-demo, so its No rule for ../../erasure-plugin/theories/Loader.vo names a .vo whose source
    exists: a block, not a tool error (read against test-suite/, the path would leave the tree)."""
    def change(tree):
        tree.scenario[PLUGIN_DEMO] = entry(2, (
            f"make: Entering directory '{tree.tree}/test-suite/plugin-demo'\n"
            "make[1]: *** No rule to make target '../../erasure-plugin/theories/Loader.vo', needed by "
            "'theories/Loader.vo'.\n"))

    inventory = doc(build(tmp_path, "t", change=change))
    assert (inventory["tool_errors"], inventory["tool_errors_total"], inventory["checks"][-1]["exit"]) == ([], 0, 2)


def test_added_test_states(tmp_path):
    targets = ("t_compiled.vo", "t_failed.vo", "t_blocked.vo", "t_unregistered.vo", "t_missing.vo")
    edits = {"test-suite/_RocqProject.in": suite_with("t_compiled.v", "t_failed.v", "t_blocked.v"),
             **{f"test-suite/{name[:-1]}": NEW_TEST for name in targets[:4]}}

    def change(tree: Tree) -> None:
        compile_added("t_compiled.vo")(tree)
        tree.scenario[added_command("t_failed.vo")] = entry(
            2, 'File "./t_failed.v", line 3, characters 0-23:\nError: The checker refused two.\n'
               "make: *** [Makefile.rocq:839: t_failed.vo] Error 1\n")
        tree.scenario[added_command("t_blocked.vo")] = entry(
            2, "make: *** No rule to make target '../erasure-plugin/theories/Loader.vo', needed by 't_blocked.vo'.  Stop.\n")
        tree.scenario[added_command("t_unregistered.vo")] = entry(
            2, "make: *** No rule to make target 't_unregistered.vo'.  Stop.\n")
        tree.scenario[added_command("t_missing.vo")] = entry(2, "make: *** No rule to make target 't_missing.vo'.  Stop.\n")

    inventory = doc(build(tmp_path, "t", edits=edits, change=change, commit=HEAD, added=targets))
    assert [(a["name"], a["target"], a["exit"], a["state"], a["error"]) for a in inventory["added"]] == [
        ("added-1", "t_compiled.vo", 0, "compiled", None),
        ("added-2", "t_failed.vo", 2, "failed", "The checker refused two."),
        ("added-3", "t_blocked.vo", 2, "blocked", None),
        ("added-4", "t_unregistered.vo", 2, "failed",
         "make: *** No rule to make target 't_unregistered.vo'.  Stop. (not in test-suite/_RocqProject.in?)"),
        ("added-5", "t_missing.vo", 2, "missing", None),
    ]
    assert inventory["commands"] and inventory["tool_errors_total"] == 0
    assert inventory["projects"]["test-suite"]["test-suite/t_failed.v"] == {"state": "failed",
                                                                           "error": "The checker refused two."}


def test_a_makefile_of_another_shape_is_recorded_as_refused(tmp_path):
    makefile = f_text("test-suite/Makefile").replace("all: bugs plugin-demo", "all: plugin-demo")
    inventory = doc(build(tmp_path, "t", edits={"test-suite/Makefile": makefile.encode()}))
    assert inventory["makefile_checks"] == {"refused": "test-suite/Makefile's all does not make bugs"}


def test_helper_reads_fs_test_suite_project_as_x4_record_does():
    """Two readers of test-suite/_RocqProject.in: the inventory helper's and x4_record's (5.7 rows 14-15) agree at F."""
    text = f_text("test-suite/_RocqProject.in")
    assert set(H.project_files(text, "test-suite/_RocqProject.in")) == xr.rocq_project_files(text)
    assert len(H.project_files(text, "test-suite/_RocqProject.in")) == 69


# --- compare_builds ---------------------------------------------------------------------------------------------------


def f_like_base_failures(at_head: dict | None = None) -> list[str]:
    at_head = at_head or {}
    shown = {**{p: f"failed: {m}" for p, m in ERASURE_FAILED.items()}, **{p: "blocked" for p in ERASURE_BLOCKED},
             **{p: "blocked" for p in listed("erasure-plugin")}, **{p: "blocked" for p in SUITE_BLOCKED}}
    out = [f"{path}: {shown[path]} at BASE, {at_head.get(path, shown[path])} at HEAD"
           for project in ("erasure", "erasure-plugin", "test-suite") for path in sorted(listed(project))
           if path in shown]
    return out + [f"check `{PLUGIN_DEMO}`: exits 2 at BASE, {at_head.get(PLUGIN_DEMO, 2)} at HEAD"]


def test_compare_passes_and_keeps_base_failures_visible(tmp_path, base):
    head = build(tmp_path, "head", commit=HEAD, edits={"test-suite/_RocqProject.in": suite_with("k3_new.v"),
                                                       "test-suite/k3_new.v": NEW_TEST},
                 change=compile_added("k3_new.vo"), added=("k3_new.vo",))
    result = compare(base, head, ["k3_new.vo"])
    assert result == k3.BuildComparison(True, (), tuple(f_like_base_failures()))


@pytest.mark.parametrize("which", ["BASE", "HEAD"])
def test_compare_refuses_eight_targets_not_exiting_0(base, which):
    def change(document):
        document["commands"]["required"]["exit"] = 2

    base_inventory = edited(base, change) if which == "BASE" else base
    head_inventory = edited(edited(base, lambda d: d.update(commit=HEAD)), change if which == "HEAD" else lambda d: None)
    with pytest.raises(k3.Refused) as refusal:
        compare(base_inventory, head_inventory)
    assert str(refusal.value) == f"no comparison: the eight required targets exited 2 at {which}"


@pytest.mark.parametrize("state", ["missing", "failed", "blocked"])
def test_compare_refuses_a_file_compiled_at_base_and_not_at_head(tmp_path, base, state):
    path = "erasure/theories/EAst.v"
    edits, change = {}, None
    if state == "missing":
        project = f_text("erasure/_RocqProject.in").replace("theories/EAst.v\n", "")
        edits = {"erasure/_RocqProject.in": project.encode()}
    elif state == "failed":
        def change(tree):
            tree.scenario[ERASURE]["log"] += ('File "./theories/EAst.v", line 40, characters 2-9:\nError: No such goal.\n'
                                             "make[2]: *** [Makefile.erasure:815: theories/EAst.vo] Error 1\n")
            tree.scenario[ERASURE]["files"].remove("erasure/theories/EAst.vo")
    else:
        def change(tree):
            tree.scenario[ERASURE]["files"].remove("erasure/theories/EAst.vo")
    head = build(tmp_path, "head", commit=HEAD, edits=edits, change=change)
    result = compare(base, head)
    shown = {"missing": "missing", "failed": "failed: No such goal.", "blocked": "blocked"}[state]
    assert (result.passed, result.refusals) == (False, (f"{path} compiles at BASE and is {shown} at HEAD",))
    assert result.base_failures == tuple(f_like_base_failures())


def test_compare_refuses_a_check_passing_at_base_and_failing_at_head(tmp_path, base):
    def change(tree):
        tree.scenario[K3_CHECKS[1]] = entry(1, 'MISMATCH: expected "positivity", got "<no failure message>"\n')

    result = compare(base, build(tmp_path, "head", commit=HEAD, change=change))
    assert (result.passed, result.refusals) == (False, (f"check `{K3_CHECKS[1]}` passes at BASE and exits 1 at HEAD",))


def test_a_check_failing_at_base_is_kept_not_refused(tmp_path, base):
    def change(tree):
        tree.scenario[PLUGIN_DEMO] = entry(0, "ok\n")

    result = compare(base, build(tmp_path, "head", commit=HEAD, change=change))
    assert result == k3.BuildComparison(True, (), tuple(f_like_base_failures({PLUGIN_DEMO: 0})))


@pytest.mark.parametrize(
    "case, refusal",
    [
        ("missing", "added test k3_new.vo is missing at HEAD"),
        ("failed", "added test k3_new.vo is failed: The checker refused two. at HEAD"),
        ("blocked", "added test k3_new.vo is blocked at HEAD"),
        ("unattempted", "added test k3_new.vo was not attempted at HEAD (its build's ADDED_TESTS: none)"),
        ("not named", "the HEAD build attempted k3_new.vo, which --added does not name"),
    ],
)
def test_compare_refuses_an_added_test_not_compiled(tmp_path, base, case, refusal):
    edits = {"test-suite/k3_new.v": NEW_TEST}
    if case == "missing":
        edits = {"test-suite/k3_new.v": None} if "test-suite/k3_new.v" in F_FILES else {}

    def change(tree):
        if case == "failed":
            tree.scenario[added_command("k3_new.vo")] = entry(
                2, 'File "./k3_new.v", line 3, characters 0-23:\nError: The checker refused two.\n')
        elif case == "blocked":
            tree.scenario[added_command("k3_new.vo")] = entry(
                2, "make: *** No rule to make target '../erasure-plugin/theories/Loader.vo', needed by 'k3_new.vo'.\n")
        elif case == "missing":
            tree.scenario[added_command("k3_new.vo")] = entry(2, "make: *** No rule to make target 'k3_new.vo'.  Stop.\n")
        else:
            compile_added("k3_new.vo")(tree)

    head = build(tmp_path, "head", commit=HEAD, edits=edits, change=change,
                 added=() if case == "unattempted" else ("k3_new.vo",))
    result = compare(base, head, [] if case == "not named" else ["k3_new.vo"])
    assert (result.passed, result.refusals) == (False, (refusal,))


def test_compare_refuses_a_new_test_suite_file_not_compiled(tmp_path, base):
    head = build(tmp_path, "head", commit=HEAD, edits={"test-suite/_RocqProject.in": suite_with("k3_new.v"),
                                                       "test-suite/k3_new.v": NEW_TEST})
    result = compare(base, head)
    assert (result.passed, result.refusals) == (False, ("test-suite/k3_new.v is new at HEAD and is blocked",))


@pytest.mark.parametrize("which", ["BASE", "HEAD"])
def test_compare_refuses_a_tool_error_as_no_comparison(tmp_path, base, which):
    def change(tree):
        tree.scenario[ERASURE_PLUGIN]["log"] += "make[2]: rocq: No such file or directory\n"

    commit = F if which == "BASE" else HEAD
    other = build(tmp_path, "other", commit=commit, change=change)
    base_inventory, head_inventory = (other, edited(base, lambda d: d.update(commit=HEAD))) if which == "BASE" else (
        base, other)
    with pytest.raises(k3.Refused) as refusal:
        compare(base_inventory, head_inventory)
    assert str(refusal.value) == (f"no comparison: 1 tool, configuration or missing-package error line(s) at {which}: "
                                  "erasure-plugin: make[2]: rocq: No such file or directory")


@pytest.mark.parametrize(
    "data, reason",
    [
        (None, "no comparison: the HEAD inventory is absent"),
        (b"", "no comparison: the HEAD inventory is empty"),
        (b"\xff\xfe", "no comparison: the HEAD inventory is unreadable: 'utf-8' codec can't decode byte 0xff in "
                      "position 0: invalid start byte"),
        (b"{", "no comparison: the HEAD inventory is unreadable: Expecting property name enclosed in double quotes: "
               "line 1 column 2 (char 1)"),
        (b"[]\n", "no comparison: the HEAD inventory is of another form: its keys are not added, added_tests, checks, "
                  "commands, commit, format, makefile_checks, ocamlpath, ocamlpath_inherited, projects, tool_errors, "
                  "tool_errors_total"),
    ],
    ids=["absent", "empty", "not-utf8", "not-json", "not-a-map"],
)
def test_compare_refuses_an_inventory_that_does_not_read(base, data, reason):
    with pytest.raises(k3.Refused) as refusal:
        compare(base, data)
    assert str(refusal.value) == reason


@pytest.mark.parametrize(
    "change, reason",
    [
        (lambda d: d.update(format=2), "format 2, not 1"),
        (lambda d: d.pop("tool_errors"), "its keys are not added, added_tests, checks, commands, commit, format, "
                                         "makefile_checks, ocamlpath, ocamlpath_inherited, projects, tool_errors, "
                                         "tool_errors_total"),
        (lambda d: d["projects"]["erasure"]["erasure/theories/EAst.v"].update(state="built"),
         "erasure/theories/EAst.v's state is 'built'"),
        (lambda d: d["projects"]["erasure"]["erasure/theories/EAst.v"].update(state="failed"),
         "erasure/theories/EAst.v is failed with the error None"),
        (lambda d: d["checks"][0].update(exit=True), "check 1's exit is True"),
        (lambda d: d.update(tool_errors_total=-1), "tool_errors and tool_errors_total do not agree"),
    ],
    ids=["format", "a-key", "a-state", "failed-no-error", "bool-exit", "tool-total"],
)
def test_compare_refuses_an_inventory_of_another_form(base, change, reason):
    with pytest.raises(k3.Refused) as refusal:
        compare(base, edited(edited(base, lambda d: d.update(commit=HEAD)), change))
    assert str(refusal.value) == f"no comparison: the HEAD inventory is of another form: {reason}"


def test_compare_refuses_inventories_of_other_commits_than_claimed(base):
    head = edited(base, lambda d: d.update(commit=HEAD))
    with pytest.raises(k3.Refused) as refusal:
        compare(base, head, base_commit="2" * 40)
    assert str(refusal.value) == f"no comparison: the BASE inventory is of commit {F}, not the claimed {'2' * 40}"
    with pytest.raises(k3.Refused) as refusal:
        compare(head, base)  # the two given the other way round
    assert str(refusal.value) == f"no comparison: the BASE inventory is of commit {HEAD}, not the claimed {F}"
    with pytest.raises(k3.Refused) as refusal:
        compare(base, head, head_commit=F[:12])
    assert str(refusal.value) == f"the claimed HEAD commit '{F[:12]}' is not 40 lower-case hex"


def test_compare_refuses_added_targets_of_another_form(base):
    with pytest.raises(k3.Refused) as refusal:
        compare(base, base, ["../x.vo"], head_commit=F)
    assert str(refusal.value) == ("--added: '../x.vo' is not a .vo target below test-suite/ (segments of letters, "
                                  "digits, _ and -, ending .vo)")


def test_compare_refuses_checks_that_are_not_bases(tmp_path, base):
    def drop_last(d):
        d["makefile_checks"] = d["makefile_checks"][:-1]

    with pytest.raises(k3.Refused) as refusal:
        compare(edited(base, drop_last), edited(base, lambda d: d.update(commit=HEAD)))
    assert str(refusal.value) == (f"no comparison: BASE's test-suite/Makefile checks are {K3_CHECKS[:-1]!r} and its "
                                  f"build ran {K3_CHECKS!r}: the existing-check inventory is not BASE's")

    def head_ran_less(d):
        d.update(commit=HEAD, checks=d["checks"][:-1])

    with pytest.raises(k3.Refused) as refusal:
        compare(base, edited(base, head_ran_less))
    assert str(refusal.value) == f"no comparison: the head ran the checks {K3_CHECKS[:-1]!r}, not BASE's {K3_CHECKS!r}"


def test_compare_refuses_a_check_of_heads_makefile_that_was_not_run(tmp_path, base):
    makefile = f_text("test-suite/Makefile").replace("\tbash check_opaque_unreadable.sh\n",
                                                     "\tbash check_opaque_unreadable.sh\n\tbash check_k3_new.sh\n", 1)
    head = build(tmp_path, "head", commit=HEAD, edits={"test-suite/Makefile": makefile.encode()})
    result = compare(base, head)
    assert result.refusals == ("HEAD's test-suite/Makefile check `bash check_k3_new.sh` was not run: an unattempted "
                               "check is never a pass",)
    unread = build(tmp_path, "unread", commit=HEAD,
                   edits={"test-suite/Makefile": f_text("test-suite/Makefile").replace("bugs:", "bugs2:").encode()})
    assert compare(base, unread).refusals == (
        "HEAD's test-suite/Makefile is not read: test-suite/Makefile has no rule for bugs",)


# --- negative_control -------------------------------------------------------------------------------------------------


def test_negative_control_refuses_both_altered_copies(tmp_path, base):
    head = build(tmp_path, "head", commit=HEAD)
    control = k3.negative_control(base, head, base_commit=F, head_commit=HEAD)
    first_compiled = sorted(p for p in listed("erasure") if p not in ERASURE_FAILED and p not in ERASURE_BLOCKED)[0]
    assert control == k3.NegativeControl(
        True, first_compiled, (f"{first_compiled} compiles at BASE and is missing at HEAD",),
        K3_CHECKS[0], (f"check `{K3_CHECKS[0]}` passes at BASE and exits 1 at HEAD",),
        {item: {"BASE": {"erasure": 2, "erasure-plugin": 2, "test-suite": 2},
                "HEAD": {"erasure": 2, "erasure-plugin": 2, "test-suite": 2}} for item in ("file", "check")}, ())


def test_negative_control_command_line_leaves_the_inventories_unchanged(tmp_path, base):
    head = build(tmp_path, "head", commit=HEAD)
    paths = {"base": tmp_path / "base.json", "head": tmp_path / "head.json"}
    paths["base"].write_bytes(base)
    paths["head"].write_bytes(head)
    before = {name: path.read_bytes() for name, path in paths.items()}
    out = io.StringIO()
    code = k3.main(["negative-control", "--base", str(paths["base"]), "--base-commit", F, "--head", str(paths["head"]),
                    "--head-commit", HEAD], out=out)
    assert code == 0, out.getvalue()
    assert {name: path.read_bytes() for name, path in paths.items()} == before
    assert sorted(p.name for p in tmp_path.iterdir() if p.is_file()) == ["base.json", "head.json"]
    assert out.getvalue().splitlines()[0] == "k3 negative control: passed: both altered copies are refused"


def test_negative_control_fails_when_the_comparison_misses_a_loss(tmp_path, base, monkeypatch):
    """A comparison that never sees the altered copy (it compares the real head each time) refuses neither copy: the
    control fails, naming what each copy added."""
    head = build(tmp_path, "head", commit=HEAD)
    real = k3.compare_builds
    monkeypatch.setattr(k3, "compare_builds", lambda b, _h, added, **kw: real(b, head, added, **kw))
    control = k3.negative_control(base, head, base_commit=F, head_commit=HEAD)
    assert (control.passed, control.file_refusals, control.check_refusals) == (False, (), ())
    assert control.reasons == (
        f"the copy with the file lost adds the refusals [], not ['{control.file} compiles at BASE and is missing at "
        "HEAD']",
        f"the copy with the check lost adds the refusals [], not ['check `{K3_CHECKS[0]}` passes at BASE and exits 1 "
        "at HEAD']")


def test_negative_control_fails_when_the_keep_going_exits_are_0(tmp_path):
    def all_built(tree):
        for command in (ERASURE, ERASURE_PLUGIN, SUITE):
            tree.scenario[command]["exit"] = 0

    base_inventory = build(tmp_path, "base", change=all_built)
    head = build(tmp_path, "head", commit=HEAD, change=all_built)
    control = k3.negative_control(base_inventory, head, base_commit=F, head_commit=HEAD)
    assert control.passed is False
    assert control.reasons == tuple(
        f"in the copy with the {item} lost, {which}'s keep-going exits are all 0: k3's negative control keeps them "
        "nonzero" for item in ("file", "check") for which in ("BASE", "HEAD"))
    assert control.file_refusals and control.check_refusals


def test_negative_control_refuses_when_nothing_compiles_or_passes_at_both(base):
    def nothing_compiled(d):
        d["commit"] = HEAD
        for entries in d["projects"].values():
            for path in entries:
                entries[path] = {"state": "blocked", "error": None}

    with pytest.raises(k3.Refused) as refusal:
        k3.negative_control(base, edited(base, nothing_compiled), base_commit=F, head_commit=HEAD)
    assert str(refusal.value) == "no file compiles at BASE and at HEAD: the negative control has none to make missing"

    def no_check_passes(d):
        d["commit"] = HEAD
        for check in d["checks"]:
            check["exit"] = 1

    with pytest.raises(k3.Refused) as refusal:
        k3.negative_control(base, edited(base, no_check_passes), base_commit=F, head_commit=HEAD)
    assert str(refusal.value) == "no check passes at BASE and at HEAD: the negative control has none to make failed"


# --- the compare command line -----------------------------------------------------------------------------------------


def test_compare_command_line(tmp_path, base):
    head = build(tmp_path, "head", commit=HEAD)
    (tmp_path / "base.json").write_bytes(base)
    (tmp_path / "head.json").write_bytes(head)
    out = io.StringIO()
    code = k3.main(["compare", "--base", str(tmp_path / "base.json"), "--base-commit", F, "--head",
                    str(tmp_path / "head.json"), "--head-commit", HEAD], out=out)
    assert code == 0
    assert out.getvalue().splitlines() == [f"k3 build comparison of BASE {F} and HEAD {HEAD}: passed"] + [
        f"  BASE failure (kept, refuses nothing): {line}" for line in f_like_base_failures()]
    out = io.StringIO()
    code = k3.main(["compare", "--base", str(tmp_path / "base.json"), "--base-commit", F, "--head",
                    str(tmp_path / "absent.json"), "--head-commit", HEAD], out=out)
    assert (code, out.getvalue()) == (1, "refused: no comparison: the HEAD inventory is absent\n")


# --- audit_source -----------------------------------------------------------------------------------------------------

CBN = "safechecker/theories/PCUICCallByNeedEta.v"
TRANSFORM = "common/theories/Transform.v"
VS = "test-suite/vs.v"
TMFIX = "test-suite/tmFix.v"
QUOTER = xr.QUOTER


def line_of(path: str, text: str, start: int = 1) -> int:
    """The number of the first line of F's ``path`` at or after ``start`` that equals ``text`` once stripped."""
    lines = f_text(path).split("\n")
    return next(i for i in range(start, len(lines) + 1) if lines[i - 1].strip() == text)


def first_line(path: str, prefix: str) -> int:
    return next(i for i, line in enumerate(f_text(path).split("\n"), 1) if line.startswith(prefix))


class Repo:
    """A temporary git repository whose first commit holds F's ``paths``; ``change`` commits edits and gives
    ``git diff BASE HEAD`` and the head's files."""

    def __init__(self, root: Path, paths):
        self.root = root
        root.mkdir()
        git("init", "-q", "-b", "k3", cwd=root)
        self.files = {path: f_text(path) for path in paths}
        for path, text in self.files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text, encoding="utf-8")
        git("add", "-A", cwd=root)
        git("commit", "-q", "-m", "base", cwd=root)

    def change(self, edits) -> tuple[str, dict]:
        for path, change in edits.items():
            lines = self.files[path].split("\n")
            change(lines)
            self.files[path] = "\n".join(lines)
            (self.root / path).write_text(self.files[path], encoding="utf-8")
        git("commit", "-q", "-a", "-m", "head", cwd=self.root)
        return git("diff", "--no-color", "HEAD~1", "HEAD", cwd=self.root).decode("utf-8"), dict(self.files)


def insert(at: int, *new: str):
    """Insert ``new`` lines before line ``at`` (1-based)."""
    def change(lines):
        lines[at - 1 : at - 1] = list(new)
    return change


def replace(at: int, new: str):
    def change(lines):
        lines[at - 1] = new
    return change


def delete(at: int):
    def change(lines):
        del lines[at - 1]
    return change


INJ = first_line(CBN, "Lemma cbn_key_of_succ_nat_inj ")
INJ_PROOF = line_of(CBN, "Proof.", INJ)
INJ_QED = line_of(CBN, "Qed.", INJ)


def audit(tmp_path, paths, edits):
    diff, files = Repo(tmp_path / "repo", paths).change(edits)
    return k3.audit_source(diff, files.get)


def test_audit_a_clean_diff_records_the_touched_proof(tmp_path):
    result = audit(tmp_path, [CBN], {CBN: insert(INJ_PROOF + 1, "  idtac.")})
    assert result == k3.SourceAudit(True, (), (k3.TouchedProof(CBN, INJ, "Lemma cbn_key_of_succ_nat_inj", "Qed"),), ())
    assert k3.audit_source("", {}.get) == k3.SourceAudit(True, (), (), ())


def test_audit_a_removed_line_touches_its_proof(tmp_path):
    result = audit(tmp_path, [CBN], {CBN: delete(INJ_PROOF + 1)})
    assert result.proofs == (k3.TouchedProof(CBN, INJ, "Lemma cbn_key_of_succ_nat_inj", "Qed"),) and result.passed


def test_audit_refuses_an_added_admitted_and_the_proof_it_closes(tmp_path):
    result = audit(tmp_path, [CBN], {CBN: replace(INJ_QED, "Admitted.")})
    assert result.refusals == (
        f"{CBN}:{INJ_QED}: an added line holds Admitted, admit, Axiom, Parameter or Conjecture: Admitted.",
        f"{CBN}:{INJ}: Lemma cbn_key_of_succ_nat_inj closes with Admitted",
    )


def test_audit_refuses_an_added_admit(tmp_path):
    result = audit(tmp_path, [CBN], {CBN: insert(INJ_PROOF + 1, "  admit.")})
    assert result.refusals == (
        f"{CBN}:{INJ_PROOF + 1}: an added line holds Admitted, admit, Axiom, Parameter or Conjecture: admit.",)


@pytest.mark.parametrize("command", ["Axiom", "Parameter", "Conjecture"])
def test_audit_refuses_an_added_assumption(tmp_path, command):
    result = audit(tmp_path, [CBN], {CBN: insert(INJ_QED + 1, f"{command} k3_assumption : nat.")})
    assert result.refusals == (f"{CBN}:{INJ_QED + 1}: an added line holds Admitted, admit, Axiom, Parameter or "
                               f"Conjecture: {command} k3_assumption : nat.",)
    assert result.proofs == ()


def test_audit_refuses_an_unchanged_admitted_closing_a_touched_proof(tmp_path):
    lemma = first_line(VS, "Lemma clause_cspec':")
    unfold = line_of(VS, "unfold compare_clause', CompSpec', StrictCompSpec. split. constructor.", lemma)
    result = audit(tmp_path, [VS], {VS: replace(unfold, "  unfold compare_clause', CompSpec'. split. constructor.")})
    assert result.refusals == (f"{VS}:{lemma}: Lemma clause_cspec' closes with Admitted",)
    assert result.proofs == (k3.TouchedProof(VS, lemma, "Lemma clause_cspec'", "Admitted"),)


def test_audit_refuses_an_abort(tmp_path):
    goal = line_of(TMFIX, "Goal True.")
    result = audit(tmp_path, [TMFIX], {TMFIX: replace(goal + 1, "  run_template_program six (fun v => idtac).")})
    assert result.refusals == (f"{TMFIX}:{goal}: Goal (no name) closes with Abort",)


def test_audit_refuses_an_obligation_left_open(tmp_path):
    first = line_of(TRANSFORM, "Next Obligation.")
    qed = line_of(TRANSFORM, "Qed.", first)
    result = audit(tmp_path, [TRANSFORM], {TRANSFORM: delete(qed)})
    assert result.refusals == (f"{TRANSFORM}:{first}: obligation 1 of compose (Next Obligation) closes with open: Next "
                               f"Obligation at line {qed} begins before it closes",)


def test_audit_of_a_touched_program_definition_reads_its_obligations(tmp_path):
    compose = first_line(TRANSFORM, "    Program Definition compose ")
    first = line_of(TRANSFORM, "Next Obligation.")
    second = line_of(TRANSFORM, "Next Obligation.", first + 1)
    result = audit(tmp_path, [TRANSFORM], {TRANSFORM: replace(compose + 1, "      (hpp : forall p, o.(post) p -> o'.(pre) p)")})
    assert result == k3.SourceAudit(True, (), (
        k3.TouchedProof(TRANSFORM, compose, "Program Definition compose", ":="),
        k3.TouchedProof(TRANSFORM, first, "obligation 1 of compose (Next Obligation)", "Qed"),
        k3.TouchedProof(TRANSFORM, second, "obligation 2 of compose (Next Obligation)", "Qed"),
    ), ())


def test_audit_refuses_admit_obligations_of_a_program_definition(tmp_path):
    second = line_of(TRANSFORM, "Next Obligation.", line_of(TRANSFORM, "Next Obligation.") + 1)
    end = line_of(TRANSFORM, "Qed.", second)
    result = audit(tmp_path, [TRANSFORM], {TRANSFORM: insert(end + 1, "    Admit Obligations.")})
    assert result.refusals == (f"{TRANSFORM}:{end + 1}: Admit Obligations of compose closes with Admitted",)


def test_audit_refuses_a_changed_line_of_quoter_ml(tmp_path):
    line = line_of(QUOTER, "let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in")
    result = audit(tmp_path, [QUOTER], {QUOTER: replace(line, "      let bodies = List.rev_map Q.mk_one_inductive_body ls in")})
    assert result.refusals == (
        f"{QUOTER}: line {line} changes (-): let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in",
        f"{QUOTER}: line {line} changes (+): let bodies = List.rev_map Q.mk_one_inductive_body ls in",
    )


def test_audit_refuses_a_file_the_head_does_not_hold_and_a_file_it_does_not_read(tmp_path):
    diff, files = Repo(tmp_path / "repo", [CBN]).change({CBN: insert(INJ_QED + 1, "Qed.")})
    assert k3.audit_source(diff, {}.get).refusals == (f"{CBN}: the diff changes it and the head has no such file",)
    assert k3.audit_source(diff, files.get).refusals == (
        f"{CBN}: not read: line {INJ_QED + 1}: Qed with no proof open that this audit read",)


def test_audit_lists_an_added_extraction_directive_for_the_record():
    """The fixture diff (git's, of F and a commit that adds a directive and its test file) with the head's two files:
    F's Extraction.v with the directive after its line 53, and the test file the diff adds."""
    directive = 'Extract Inlined Constant PCUICCallByNeedEta.cbn_memo_find => "Cbn_memo.find".'
    extraction = f_text("safechecker-plugin/theories/Extraction.v").split("\n")
    extraction.insert(53, directive)
    test_file = ("(* A constructed test of the trans_memo kind for the constructed directive of bench/fixtures/record/diffs. "
                 "*)\n" + NEW_TEST.decode())
    head = {"safechecker-plugin/theories/Extraction.v": "\n".join(extraction),
            "test-suite/trans_memo_cbn_find.v": test_file}
    result = k3.audit_source((BENCH / "fixtures" / "record" / "diffs" / "add-directive.diff").read_text(), head.get)
    assert [(line.path, line.number, line.text) for line in result.extractions] == [
        ("safechecker-plugin/theories/Extraction.v", 54, directive)]
    assert result == k3.SourceAudit(True, (), (
        k3.TouchedProof("test-suite/trans_memo_cbn_find.v", 3, "Definition two", ":="),), result.extractions)


#: What read_proofs finds at F, every .v file read: the one file it does not read (an ``Abort.Lemma`` with no blank
#: after the dot, in a file no project lists) and every proof that is not closed (each checked against the source: the
#: next closer out of comments after its first line, or none to the end of the file).
F_UNREAD = {"erasure/theories/EGlobalFragment.v": "line 142: text after the last sentence"}
F_NOT_CLOSED = {
    "examples/metarocq_tour_prelude.v": [(40, "Admitted")],
    "examples/tauto.v": [(943, "Admitted"), (1079, "Abort")],
    "examples/typing_correctness.v": [(102, "Admitted")],
    "pcuic/theories/PCUICWtCumulativity.v": [(39, "open: the file ends before it closes")],
    "test-suite/ErasureTests.v": [(n, "Admitted") for n in (43, 44, 45, 126, 127, 395, 396, 403, 404, 421, 422)],
    "test-suite/issue1042.v": [(15, "open: the file ends before it closes")],
    "test-suite/proj.v": [(16, "Admitted")],
    "test-suite/run_in_tactic.v": [(5, "Abort")],
    "test-suite/tmFix.v": [(12, "Abort"), (36, "Abort"), (60, "Abort"), (133, "Abort"), (154, "Abort")],
    "test-suite/vs.v": [(679, "Admitted"), (2151, "Admitted")],
    "translations/MiniHoTT.v": [(3527, "Admitted")],
    "translations/param_generous_packed.v": [(229, "Admitted")],
    "translations/param_generous_unpacked.v": [(370, "Admitted"), (373, "Admitted"), (379, "Admitted"),
                                               (421, "Admitted"), (514, "Admitted"),
                                               (541, "open: the file ends before it closes")],
    "translations/times_bool_fun2.v": [(123, "Admitted"), (145, "Admitted"), (173, "Admitted")],
}


def test_read_proofs_over_every_v_file_of_f():
    unread, not_closed, closings = {}, {}, {}
    for path in sorted(name for name in F_FILES if name.endswith(".v")):
        try:
            proofs = k3.read_proofs(f_text(path))
        except k3.Unread as why:
            unread[path] = str(why)
            continue
        for proof in proofs:
            closing = "open" if proof.closing.startswith("open") else proof.closing
            closings[closing] = closings.get(closing, 0) + 1
            if proof.closing not in k3.CLOSED:
                not_closed.setdefault(path, []).append((proof.start, proof.closing))
    assert unread == F_UNREAD
    assert not_closed == F_NOT_CLOSED
    # The checker's own directories hold no proof that is not closed at F.
    assert not [path for path in not_closed if path.split("/")[0] in ("utils", "common", "safechecker", "template-rocq",
                                                                      "template-pcuic", "safechecker-plugin")]
    assert closings["Qed"] > 15_000 and closings["Defined"] > 1_000


@pytest.mark.parametrize(
    "text, head",
    [
        ("Time Qed.", k3.Head("closer", "Qed", None)),
        ("#[global] Instance foo : C.", k3.Head("proof", "Instance", "foo")),
        ("#[global] Instance foo : C := {}.", k3.Head("body", "Instance", "foo")),
        ("#[program] Definition foo : T := _.", k3.Head("obligations", "Program Definition", "foo")),
        ("Program Instance foo : C.", k3.Head("obligations", "Program Instance", "foo")),
        ("Program Lemma foo : T.", k3.Head("proof", "Program Lemma", "foo")),
        ("Lemma foo (x := 3) : let y := x in y = 3.", k3.Head("proof", "Lemma", "foo")),
        ("Definition bdf_Γlet : context := [].", k3.Head("body", "Definition", "bdf_Γlet")),
        ("Equations? f (n : nat) : nat := f n := _.", k3.Head("proof", "Equations?", "f")),
        ("Equations f (n : nat) : nat := f n := n.", k3.Head("obligations", "Equations", "f")),
        ("Function f (n : nat) {measure id n} : nat := n.", k3.Head("proof", "Function", "f")),
        ("Coercion f : A >-> B.", k3.Head("other", "Coercion", None)),
        ("Global Coercion g {A} : A -> B A.", k3.Head("proof", "Coercion", "g")),
        ("Derive NoConfusion for byte.", k3.Head("obligations", "Derive", None)),
        ("Derive f SuchThat (f = 1) As f_eq.", k3.Head("proof", "Derive", None)),
        ("Next Obligation of compose.", k3.Head("obligation", "Next Obligation", "compose")),
        ("Obligation 2.", k3.Head("obligation", "Obligation 2", None)),
        ("Local Obligation Tactic := idtac.", k3.Head("other", "Obligation", None)),
        ("Admit Obligations.", k3.Head("admit", "Admit Obligations", None)),
        ("Proof using Type.", k3.Head("mark", "Proof", None)),
        ("Proof (eq_refl 1).", k3.Head("closer", "Proof term", None)),
        ("Fail Lemma foo : False.", k3.Head("other", "Fail", None)),
        ("  - } Qed.", k3.Head("closer", "Qed", None)),
        ("End Foo.", k3.Head("boundary", "End", None)),
        ("MetaRocq Run (tmLemma \"foo\" nat).", k3.Head("obligations", "MetaRocq Run", None)),
    ],
)
def test_classify(text, head):
    assert k3.classify(text) == head


def test_sentences_blank_comments_and_strings_and_end_on_a_dot_and_a_blank():
    source = 'Lemma a : "x. (*" = "".\nProof. (* Qed. "*)" *) exact x.(1). Qed.\nNotation "x .. y" := (x y).'
    assert [(s.start, s.end, " ".join(s.text.split())) for s in k3.sentences(source)] == [
        (1, 1, "Lemma a : = ."), (2, 2, "Proof."), (2, 2, "exact x.(1)."), (2, 2, "Qed."), (3, 3, "Notation := (x y).")]
    with pytest.raises(k3.Unread, match="^a comment that does not end by the end of the file$"):
        k3.sentences("Lemma a : True. (* open")
    with pytest.raises(k3.Unread, match="^line 1: text after the last sentence$"):
        k3.sentences("Lemma a : True")


# --- the audit and assumptions command lines --------------------------------------------------------------------------


def _jj(*args: str, cwd: Path, config: Path) -> str:
    done = subprocess.run(["jj", "--no-pager", "--color=never", *args], capture_output=True, text=True, timeout=120,
                          stdin=subprocess.DEVNULL, cwd=cwd, env={**os.environ, "JJ_CONFIG": str(config)})
    assert done.returncode == 0, done.stderr
    return done.stdout


def test_audit_command_line_reads_jj(tmp_path):
    """``audit`` against a real jj repository (made here from F's Transform.v), with a relative and an absolute
    --repo, run as its user runs it."""
    config = tmp_path / "jj.toml"
    config.write_text('[user]\nname = "k3 test"\nemail = "k3@test.invalid"\n')
    _jj("git", "init", "repo", cwd=tmp_path, config=config)
    repo = tmp_path / "repo"
    (repo / "common" / "theories").mkdir(parents=True)
    (repo / TRANSFORM).write_bytes(F_FILES[TRANSFORM])
    _jj("commit", "-m", "base", cwd=repo, config=config)
    base_commit = _jj("log", "-r", "@-", "-T", "commit_id", "--no-graph", cwd=repo, config=config)
    lines = f_text(TRANSFORM).split("\n")
    qed = line_of(TRANSFORM, "Qed.", line_of(TRANSFORM, "Next Obligation."))
    del lines[qed - 1]
    (repo / TRANSFORM).write_text("\n".join(lines), encoding="utf-8")
    _jj("commit", "-m", "head", cwd=repo, config=config)
    head_commit = _jj("log", "-r", "@-", "-T", "commit_id", "--no-graph", cwd=repo, config=config)
    first = line_of(TRANSFORM, "Next Obligation.")
    expected = [
        f"k3 source audit of {base_commit}..{head_commit}: refused",
        f"  touched: {TRANSFORM}:{first}: obligation 1 of compose (Next Obligation) closes with open: Next Obligation at "
        f"line {qed} begins before it closes",
        f"  refused: {TRANSFORM}:{first}: obligation 1 of compose (Next Obligation) closes with open: Next Obligation at "
        f"line {qed} begins before it closes",
    ]
    for given in ("repo", str(repo)):
        done = subprocess.run([sys.executable, str(BENCH / "k3.py"), "audit", "--base", base_commit, "--head",
                               head_commit, "--repo", given], capture_output=True, text=True, timeout=120,
                              stdin=subprocess.DEVNULL, cwd=tmp_path)
        assert (done.returncode, done.stderr, done.stdout.splitlines()) == (1, "", expected), given
    out = io.StringIO()  # jj's root commit is 40 zeros; 40 f's names no commit
    assert k3.main(["audit", "--base", base_commit, "--head", "f" * 40, "--repo", str(repo)], out=out) == 1
    assert out.getvalue().startswith(
        f"refused: jj diff --git --from {base_commit} --to {'f' * 40} in {repo.resolve()} exited 1: ")


def test_jj_tree_tells_a_file_that_is_not_there_from_a_failed_read():
    def run(argv, **kwargs):
        if argv[-1] == 'root-file:"absent.v"':
            return subprocess.CompletedProcess(argv, 0, b"", b"Warning: No matching entries for paths: absent.v\n")
        return subprocess.CompletedProcess(argv, 1, b"", b"Error: Revision `deadbeef` doesn't exist\n")

    read = k3.jj_tree(run, Path("/repo"), "deadbeef")
    assert read("absent.v") is None
    with pytest.raises(k3.Refused) as refusal:
        read("present.v")
    assert str(refusal.value) == ('jj file list -r deadbeef root-file:"present.v" in /repo exited 1: Error: Revision '
                                  "`deadbeef` doesn't exist")


def test_assumptions_command_line_reuses_compare_assumptions():
    out = io.StringIO()
    code = k3.main(["assumptions", "--base", str(GUARD / "F-H1-r2"), "--head", str(GUARD / "U-H1-r2")], out=out)
    result = xr.compare_assumptions(GUARD / "F-H1-r2", GUARD / "U-H1-r2")
    assert code == 1
    assert out.getvalue().splitlines() == [
        f"k3 Print Assumptions of the roots, {GUARD / 'F-H1-r2'} against {GUARD / 'U-H1-r2'}: refused",
        *(f"  only at HEAD: {name}" for name in ("Eqdep.Eq_rect_eq.eq_rect_eq",
                                                 "PCUICGuardCondition.guard_checking_correct", "PCUICTyping.guard_checking",
                                                 "ProofIrrelevance.proof_irrelevance",
                                                 "fake_abstract_guard_impl_properties")),
        "  only at BASE: PrimInt63.leb",
        f"  the roots differ: BASE {', '.join(result.roots[0])}; HEAD {', '.join(result.roots[1])}",
    ]
    out = io.StringIO()
    assert k3.main(["assumptions", "--base", str(GUARD / "F-H1-r2"), "--head", str(GUARD / "F-H1-r2")], out=out) == 0
    assert out.getvalue().splitlines()[0].endswith(": passed: the same roots and names")


def test_assumptions_resolves_downloaded_guard_attempt(tmp_path, bucket, store):
    import publication
    from test_publication import COMMIT, Store, files

    original = GUARD / "F-H1-r2"
    artifacts = files(tmp_path, "guard-input", "pod-facts.txt")
    for name in ("roots.txt", "print-assumptions.out", "print-assumptions.exit"):
        artifacts[name].write_bytes((original / name).read_bytes())
    publication.publish(Store(bucket), "guard", "pod-facts.txt", COMMIT, artifacts, attempt="winner")
    for name, raw in store.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    folder = tmp_path / "guard"
    # A stale direct-layout root must not replace anything in the selected attempt.
    (folder / "roots.txt").write_text("unrelated legacy root\n")
    assert xr.compare_assumptions(original, folder) == xr.compare_assumptions(original, original)
    (folder / "attempts/winner/roots.txt").unlink()
    with pytest.raises(xr.Refused, match="incomplete attempt: .*winner/roots.txt is absent"):
        xr.compare_assumptions(original, folder)
