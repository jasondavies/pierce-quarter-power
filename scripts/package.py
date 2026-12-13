#!/usr/bin/env python3
"""Prepare an isolated pdfLaTeX submission and a portable source snapshot."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
PREFIX = "pierce-quarter-power"
TEX = DIST / f"{PREFIX}-tex.zip"
FULL = DIST / f"{PREFIX}.zip"
DATE = (2026, 12, 13, 0, 0, 0)
DOCS = ["README.md", "AUDIT.md", "LITERATURE.md", "SUBMISSION.md", "VERIFICATION.md"]
FILES = [
    ".gitattributes", ".gitignore", "LICENSE", "Makefile", "verification.txt",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
    "formalization.yaml", "Axioms.lean", "Challenge.lean", "PierceQuarter.lean",
    "Solution.lean", "paper/paper.pdf", "paper/paper.tex", "scripts/build_paper.py",
    "scripts/check_math.py", "scripts/check_sources.py", "scripts/controls.py",
    "scripts/package.py", "scripts/verify.py", *DOCS,
]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def snapshot():
    files = sorted(FILES + [p.relative_to(ROOT).as_posix()
                            for p in (ROOT / "PierceQuarter").glob("*.lean")])
    require(len(files) == len(set(files)), "Duplicate source entry")
    for name in files:
        path = ROOT / name
        require(path.is_file() and path == path.resolve() and path.stat().st_size > 0,
                f"Missing, empty or linked source {name}")
    if (ROOT / ".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        names = set(tracked.decode("utf-8").rstrip("\0").split("\0"))
        require(names == set(files), f"Review archive list against Git: {names ^ set(files)}")
    return files


def links(files):
    count = 0
    for doc in DOCS:
        for url in re.findall(r"\[[^]\n]*\]\(([^)\n]+)\)", (ROOT / doc).read_text("utf-8")):
            parts = urlsplit(url)
            if parts.scheme in ("https", "mailto") or not parts.path:
                continue
            dest = unquote(parts.path)
            require(dest in files, f"Bad local link in {doc}: {url}")
            count += 1
    print(f"Checked {count} relative file links in the Markdown documents.")


def archive(target, entries, write):
    if write:
        with ZipFile(target, "w") as z:
            for name, file in entries:
                info = ZipInfo(name, DATE)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                z.writestr(info, file.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(target) as z:
        require(z.namelist() == [n for n, _ in entries], f"Unexpected files in {target.name}")
        for name, file in entries:
            require(z.read(name) == file.read_bytes(), f"Stale archive entry {name}")
    item = "file" if len(entries) == 1 else "files"
    print(f"Checked {target.name} with {len(entries)} {item}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="inspect the existing archives")
    args = parser.parse_args()
    files = snapshot()
    links(files)
    DIST.mkdir(exist_ok=True)
    archive(TEX, [("paper.tex", ROOT / "paper/paper.tex")], not args.check)
    archive(FULL, [(PREFIX + "/" + s, ROOT / s) for s in files], not args.check)
    checksums = DIST / "SHA256SUMS"
    text = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                   for p in (ROOT / "paper/paper.tex", ROOT / "paper/paper.pdf", TEX, FULL))
    if not args.check:
        checksums.write_bytes(text.encode("ascii"))
    require(checksums.read_bytes() == text.encode("ascii"), "Unexpected SHA256SUMS")
    print(text, end="")


if __name__ == "__main__":
    main()
