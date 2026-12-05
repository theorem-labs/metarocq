"""``h1.image``: H1's image by its pinned digest, its repository from the environment, every other form refused."""

import pytest

import h1


def test_image_is_the_repository_at_the_pinned_digest():
    assert h1.image({h1.REPO_ENV: "registry.invalid/a/b"}) == f"registry.invalid/a/b@{h1.IMAGE_DIGEST}"


@pytest.mark.parametrize(
    "environ",
    [
        {},
        {h1.REPO_ENV: ""},
        {h1.REPO_ENV: "registry.invalid/a/b:latest"},
        {h1.REPO_ENV: f"registry.invalid/a/b@{h1.IMAGE_DIGEST}"},
        {h1.REPO_ENV: "noslash"},
        {h1.REPO_ENV: "registry.invalid/a/b "},
    ],
    ids=["unset", "empty", "tag", "digest", "no path", "space"],
)
def test_image_refuses_a_repository_of_another_form(environ):
    with pytest.raises(h1.Refused):
        h1.image(environ)
