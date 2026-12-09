"""Host H1 of BET-1402: the image every bench Job runs, by digest (spec v4, "Where the work runs").

The image's repository path is not written in this public repository: its name holds a word the push's leak check
refuses. The renderers read it from ``BET2428_H1_IMAGE_REPO`` (the reference without its digest, as
``dispatch://BET-2428/spec`` names it) and pin the digest here, so a rendered Job always runs H1's image by digest.
"""

from __future__ import annotations

import os
import re
from collections.abc import Mapping

IMAGE_DIGEST = "sha256:e2c2afa52c0930f4c9ca148ebc41d5d8ec25b7929788baadaf62fae2b551bbad"
REPO_ENV = "BET2428_H1_IMAGE_REPO"
_REPO = re.compile(r"[a-z0-9][a-z0-9.-]*(?::[0-9]+)?(?:/[a-z0-9][a-z0-9._-]*)+")


class Refused(ValueError):
    """The image repository is absent or of another form."""


def image(environ: Mapping[str, str] | None = None) -> str:
    """``<repository>@<IMAGE_DIGEST>``; :class:`Refused` when ``BET2428_H1_IMAGE_REPO`` is unset, empty, carries a tag
    or a digest, or is no repository path."""
    environ = os.environ if environ is None else environ
    repo = environ.get(REPO_ENV)
    if not repo:
        raise Refused(f"{REPO_ENV} is not set: the H1 image's repository, as dispatch://BET-2428/spec names it")
    if not _REPO.fullmatch(repo):
        raise Refused(f"{REPO_ENV} is {repo!r}: not a repository path without a tag or a digest")
    return f"{repo}@{IMAGE_DIGEST}"
