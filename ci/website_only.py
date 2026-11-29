#!/usr/bin/env python3
"""Whether a pull request or merge queue entry changes only the website
(`website/`: the blog's posts, their images and the pages around them),
which website.yml builds and no job of ci.yml reads, but the static checks,
which always run. The Lean and Rust jobs of such a run have nothing to
check, and do nothing.

  website_only.py < PATHS

`PATHS` are the changed paths, one per line. None at all is not a change to
the website: a run whose changes are not known runs every job.

It prints, for $GITHUB_OUTPUT, `website-only=true` or `website-only=false`.
"""

import sys

WEBSITE = "website/"


def website_only(paths):
    paths = list(paths)
    return bool(paths) and all(p.startswith(WEBSITE) for p in paths)


def main():
    paths = [line.strip() for line in sys.stdin if line.strip()]
    print(f"website-only={str(website_only(paths)).lower()}")


if __name__ == "__main__":
    main()
