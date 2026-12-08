#!/usr/bin/env python3
"""BET-2428's guard profile in the extracted machine (branch bet-2428/guard-profile only; plan.md v44, "Current G1
action: measure the guard's operations without perf").

``python3 guard_profile_patch.py <src dir>`` rewrites ``pCUICCallByNeedEta.ml`` and ``.mli`` of ``<src dir>``, after
``probe_patch.py`` wrote the format-2 probe's hooks (``clean_extraction.sh`` runs both, in that order). It accepts only
PCAND's extraction (commit 5838cecf2cc01b4ba8d502b9669a1aadb79df9c8), the files whose sha256 :data:`PINNED` gives:

- the rejected guard ``cbn_susp_same`` is kept, byte for byte but its name, as ``cbn_susp_same_reference``;
- a new ``cbn_susp_same``, the observed binding, calls ``Guard_profile`` (``src/guard_profile.ml``) around the six
  operations of the reference, in its order and with each of its short circuits (``bench/PROBE.md``,
  "BET2428-GUARD"); its one caller, ``cbn_conv_slot``, is unchanged and so calls the observed binding;
- ``let () = Guard_profile.writer "<digest>"`` follows it, the digest being :func:`writer_digest` of the
  ``guard_profile.ml`` and ``guard_profile.mli`` beside the extracted files;
- the ``.mli`` exports ``cbn_susp_same_reference`` beside ``cbn_susp_same``, of the same type.

Before anything is written, both files are classified:

- each is PCAND's pinned file (its sha256), every anchor of :data:`ANCHORS` is found in it exactly once and its
  result nowhere, and each required text exactly once: the patch is made (an extraction);
- each is exactly the patched form of the pinned file for the current writer digest (its anchors' results found
  once; with them undone, the pinned sha256): the patch is already made (a later build of a patched tree), and
  nothing is written;
- anything else refuses: a missing or unreadable file (the two runtime files included), a file of another sha256
  (a malformed, partial or other extraction), one file patched and the other not, a patch of another writer
  digest, an anchor found another number of times.

A refusal writes nothing, prints ``guard_profile_patch: refused: <reason>`` to standard error and exits 1, so the
build stops. Exit 0 prints one line per file, ``made`` or ``already made``; each file is replaced through a temporary
file in the same directory. Tested by ``bench/test_guard_profile.py::test_guard_profile_patch_rows`` over PCAND's
real files (``bench/guard_profile/pcand-src/``), and in the native capture by row G11 (``bench/README.md``).

PCAND's files are the ``src/`` of its published ``extracted-src.tar.gz``, sha256
``759a6b62e97f6fa2c31cdca762f9612fa72631482fb5f17096b61b80826cd157``, retrieved by::

    gcloud storage cp gs://theorem-build-io/results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/attempts/4eb64ed1bc094c3b8f86356de74aad49/extracted-src.tar.gz .

The guard is at ``pCUICCallByNeedEta.ml:3060-3078`` there, its caller in ``cbn_conv_slot`` at line 3098.
"""

from __future__ import annotations

import hashlib
import os
import sys
from pathlib import Path
from typing import NamedTuple

ML, MLI = "pCUICCallByNeedEta.ml", "pCUICCallByNeedEta.mli"
#: sha256 of PCAND's two extracted files (after its ``probe_patch.py``), from the published extracted-src.tar.gz.
PINNED = {
    ML: "1a3af9642c0e931ed9a2d122b5137fa3ceff18dba5c47af8f951ff88fb3af5fc",
    MLI: "605533a72a348afe83c857967fe3984abb2e197af4c0f5e3add2db1d57537132",
}
#: The published tarball the pins come from.
SOURCE_TARBALL = ("gs://theorem-build-io/results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/"
                  "attempts/4eb64ed1bc094c3b8f86356de74aad49/extracted-src.tar.gz")
SOURCE_TARBALL_SHA256 = "759a6b62e97f6fa2c31cdca762f9612fa72631482fb5f17096b61b80826cd157"
#: The runtime beside the extracted files; :func:`writer_digest` hashes it.
RUNTIME = ("guard_profile.ml", "guard_profile.mli")
DIGEST_MARK = "@WRITER_DIGEST@"


class Refused(Exception):
    """The files are not in a state the patch can write or accept: the message says which."""


class Anchor(NamedTuple):
    file: str
    name: str  # what the rewrite does (named in a refusal)
    before: str
    after: str  # may hold DIGEST_MARK, the writer digest
    requires: tuple[str, ...] = ()  # texts of the same file the rewrite relies on, each found exactly once
    absent: tuple[str, ...] = ()  # texts an extraction must not hold


_GUARD_BODY = """\
  match cbn_heap_get a1 s with
  | Some c ->
    (match c with
     | CbnCSusp (vs1, n1, o1, c1) ->
       (match cbn_heap_get a2 s with
        | Some c0 ->
          (match c0 with
           | CbnCSusp (vs2, n2, o2, c2) ->
             (&&)
               ((&&) ((&&) (Nat.eqb n1 n2) (Nat.eqb o1 o2))
                 (cbn_same_id c1 c2))
               (forallb2 cbn_slot_same vs1 vs2)
           | _ -> false)
        | None -> false)
     | _ -> false)
  | None -> false
"""

_GUARD_BEFORE = f"""\
(** val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool **)

let cbn_susp_same a1 a2 s =
{_GUARD_BODY}"""

# The observed binding (PROBE.md, "BET2428-GUARD", "Where the timer is"). Each stage's operation is the reference's
# expression, run once: unselected, directly; selected, inside Guard_profile.measure, whose closure is made only on
# that branch. The counts are Guard_profile.counts' cells (guard_profile.mli). Short circuits as the reference's
# (&&): N before O before ID before E, each only after the one before answered true.
_OBSERVED = """\
(** val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool **)

(* BET-2428's guard profile (bench/PROBE.md, "BET2428-GUARD"): cbn_susp_same_reference
   with each of its six operations counted, and the one Guard_profile.visit selects
   timed.  The operations, their order and their short circuits are the reference's;
   each runs once, and its result is the reference's. *)
let cbn_susp_same a1 a2 s =
  if not !Guard_profile.counting then cbn_susp_same_reference a1 a2 s
  else begin
    let n = Guard_profile.counts in
    let k = Guard_profile.visit () in
    n.(0) <- n.(0) + 1;
    let h1 =
      if k = 0 then Guard_profile.measure 0 (fun () -> cbn_heap_get a1 s)
      else cbn_heap_get a1 s
    in
    (match h1 with
     | Some (CbnCSusp _) -> n.(6) <- n.(6) + 1
     | Some (CbnCDone _) -> n.(7) <- n.(7) + 1
     | Some CbnCBusy -> n.(8) <- n.(8) + 1
     | Some (CbnCFwd _) -> n.(9) <- n.(9) + 1
     | None -> n.(10) <- n.(10) + 1);
    match h1 with
    | Some (CbnCSusp (vs1, n1, o1, c1)) ->
      n.(1) <- n.(1) + 1;
      let h2 =
        if k = 1 then Guard_profile.measure 1 (fun () -> cbn_heap_get a2 s)
        else cbn_heap_get a2 s
      in
      (match h2 with
       | Some (CbnCSusp _) -> n.(11) <- n.(11) + 1
       | Some (CbnCDone _) -> n.(12) <- n.(12) + 1
       | Some CbnCBusy -> n.(13) <- n.(13) + 1
       | Some (CbnCFwd _) -> n.(14) <- n.(14) + 1
       | None -> n.(15) <- n.(15) + 1);
      (match h2 with
       | Some (CbnCSusp (vs2, n2, o2, c2)) ->
         n.(2) <- n.(2) + 1;
         let bn =
           if k = 2 then Guard_profile.measure 2 (fun () -> Nat.eqb n1 n2)
           else Nat.eqb n1 n2
         in
         if bn then n.(16) <- n.(16) + 1 else n.(17) <- n.(17) + 1;
         bn
         && (n.(3) <- n.(3) + 1;
             let bo =
               if k = 3 then Guard_profile.measure 3 (fun () -> Nat.eqb o1 o2)
               else Nat.eqb o1 o2
             in
             if bo then n.(18) <- n.(18) + 1 else n.(19) <- n.(19) + 1;
             bo
             && (n.(4) <- n.(4) + 1;
                 let bi =
                   if k = 4 then Guard_profile.measure 4 (fun () -> cbn_same_id c1 c2)
                   else cbn_same_id c1 c2
                 in
                 if bi then n.(20) <- n.(20) + 1 else n.(21) <- n.(21) + 1;
                 bi
                 && (n.(5) <- n.(5) + 1;
                     let be =
                       if k = 5 then
                         Guard_profile.measure 5 (fun () -> forallb2 cbn_slot_same vs1 vs2)
                       else forallb2 cbn_slot_same vs1 vs2
                     in
                     if be then n.(22) <- n.(22) + 1 else n.(23) <- n.(23) + 1;
                     be)))
       | _ -> false)
    | _ -> false
  end

(* The writer-source digest of guard_profile.ml and guard_profile.mli (guard_profile_patch.py);
   the header line, when the profile is configured. *)
let () = Guard_profile.writer "@WRITER_DIGEST@"
"""

_GUARD_AFTER = f"""\
(** val cbn_susp_same_reference : cbn_haddr -> cbn_haddr -> cbn_state -> bool **)

let cbn_susp_same_reference a1 a2 s =
{_GUARD_BODY}
{_OBSERVED}"""

_CELL_TYPE = """\
type cbn_cell =
| CbnCSusp of cbn_slot list * nat * nat * cbn_code
| CbnCDone of cbn_value
| CbnCBusy
| CbnCFwd of cbn_haddr

"""

_CALLER = """\
            if cbn_haddr_eqb a1 a2
            then CbnCOk ((true, rs), s)
            else if cbn_susp_same a1 a2 s
                 then CbnCOk ((true, rs), s)
                 else cbn_conv_eval d0 lvl le x1 x2 rs s
"""

_VAL = "val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool\n"

ANCHORS: tuple[Anchor, ...] = (
    Anchor(
        file=ML,
        name="the reference and the observed guard",
        before=_GUARD_BEFORE,
        after=_GUARD_AFTER,
        # The observed binding matches every constructor of cbn_cell, and cbn_conv_slot is the guard's one caller.
        requires=(_CELL_TYPE, _CALLER),
        absent=("cbn_susp_same_reference", "Guard_profile"),
    ),
    Anchor(
        file=MLI,
        name="the reference's signature",
        before=_VAL,
        after="val cbn_susp_same_reference : cbn_haddr -> cbn_haddr -> cbn_state -> bool\n\n" + _VAL,
        absent=("cbn_susp_same_reference",),
    ),
)

#: The number of times the name ``cbn_susp_same`` (as a whole word) occurs in PCAND's .ml: its comment, its
#: definition and its one call.
GUARD_NAME_USES = 3


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _word_count(text: bytes, word: bytes) -> int:
    """The occurrences of ``word`` not inside a longer identifier."""
    n, start = 0, 0
    ident = set(b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'")
    while (i := text.find(word, start)) >= 0:
        end = i + len(word)
        if (i == 0 or text[i - 1] not in ident) and (end == len(text) or text[end] not in ident):
            n += 1
        start = end
    return n


def _read(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as error:
        raise Refused(f"{path}: does not read: {error}") from None


def writer_digest(src: Path) -> str:
    """The writer-source digest: the sha256 of the text ``sha256sum guard_profile.ml guard_profile.mli`` prints in
    ``src`` (``<hex>  guard_profile.ml\\n<hex>  guard_profile.mli\\n``). :class:`Refused` when either is missing."""
    lines = "".join(f"{_sha256(_read(src / name))}  {name}\n" for name in RUNTIME)
    return _sha256(lines.encode())


def _after(anchor: Anchor, digest: str) -> bytes:
    return anchor.after.replace(DIGEST_MARK, digest).encode()


def _anchors(file: str) -> list[Anchor]:
    return [anchor for anchor in ANCHORS if anchor.file == file]


def patch_text(file: str, original: bytes, digest: str) -> bytes:
    """The patched form of PCAND's ``original`` of ``file``: :class:`Refused` when it is not the pinned file or an
    anchor or required text is not found exactly once, or an absent text is found."""
    if _sha256(original) != PINNED[file]:
        raise Refused(f"{file}: sha256 {_sha256(original)} is not PCAND's {PINNED[file]}")
    text = original
    for anchor in _anchors(file):
        for required in anchor.requires:
            if (n := text.count(required.encode())) != 1:
                raise Refused(f"{file}: {anchor.name}: a text it relies on is found {n} times (expected 1): "
                              f"{required.splitlines()[0]!r}")
        for absent in anchor.absent:
            if absent.encode() in text:
                raise Refused(f"{file}: {anchor.name}: the extraction already holds {absent!r}")
        before, after = anchor.before.encode(), _after(anchor, digest)
        if (n := text.count(before)) != 1:
            raise Refused(f"{file}: {anchor.name}: the text to rewrite is found {n} times (expected 1)")
        text = text.replace(before, after)
    if file == ML and (n := _word_count(original, b"cbn_susp_same")) != GUARD_NAME_USES:
        raise Refused(f"{file}: cbn_susp_same is named {n} times (expected {GUARD_NAME_USES}: its comment, its "
                      f"definition and its call in cbn_conv_slot)")
    return text


def original_text(file: str, patched: bytes, digest: str) -> bytes | None:
    """PCAND's original of ``file`` when ``patched`` is exactly its patched form for ``digest``; else None. Each
    anchor's result must be found once and its text only inside that result (the ``.mli``'s result holds its text)."""
    text = patched
    for anchor in reversed(_anchors(file)):
        before, after = anchor.before.encode(), _after(anchor, digest)
        if text.count(after) != 1 or text.count(before) != after.count(before):
            return None
        text = text.replace(after, before)
    if _sha256(text) != PINNED[file] or patch_text(file, text, digest) != patched:
        return None
    return text


def plan(src: Path) -> list[tuple[Path, bytes, bytes, str]]:
    """For each file: its path, its text, its patched text and its state (``made`` or ``already made``); nothing
    written. :class:`Refused` as the module docstring says."""
    digest = writer_digest(src)
    out = []
    for file in PINNED:
        path = src / file
        text = _read(path)
        if _sha256(text) == PINNED[file]:
            out.append((path, text, patch_text(file, text, digest), "made"))
        elif original_text(file, text, digest) is not None:
            out.append((path, text, text, "already made"))
        else:
            raise Refused(f"{path}: sha256 {_sha256(text)} is neither PCAND's {PINNED[file]} nor its patched form for "
                          f"the writer digest {digest} of {', '.join(RUNTIME)}")
    states = {state for _path, _text, _patched, state in out}
    if len(states) > 1:
        made = [path.name for path, _text, _patched, state in out if state == "already made"]
        raise Refused(f"partly patched: only {made} are already patched; extract again")
    return out


def apply(src: Path) -> list[str]:
    """Patch ``src`` (both files, or neither when the plan refuses) and return one line per file."""
    planned = plan(src)
    for path, text, patched, _state in planned:
        if patched != text:
            tmp = path.with_name(path.name + ".guard-patch-tmp")
            tmp.write_bytes(patched)
            os.chmod(tmp, path.stat().st_mode & 0o7777)
            os.replace(tmp, path)
    return [f"guard_profile_patch: {path.name}: {state}" for path, _text, _patched, state in planned]


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: guard_profile_patch.py <src dir>", file=sys.stderr)
        return 2
    try:
        lines = apply(Path(argv[1]))
    except Refused as error:
        print(f"guard_profile_patch: refused: {error}", file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
