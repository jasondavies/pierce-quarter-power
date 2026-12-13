#!/usr/bin/env python3
"""Build the single-file manuscript in isolation, or test the TeX archive."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "paper" / "paper.tex"
PDF = ROOT / "paper" / "paper.pdf"
ARCHIVE = ROOT / "dist" / "pierce-quarter-power-tex.zip"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_text(tex):
    labels = re.findall(r"\\label{([^}]+)}", tex)
    refs = set(re.findall(r"\\(?:eq)?ref{([^}]+)}", tex))
    require(len(labels) == len(set(labels)), "Duplicate equation or theorem label")
    require(refs.issubset(labels), f"Missing labels: {refs - set(labels)}")
    items = re.findall(r"\\bibitem{([^}]+)}", tex)
    cites = {name for group in re.findall(r"\\cite(?:\[[^\]]*\])?{([^}]+)}", tex)
             for name in group.split(",")}
    require(len(set(items)) == len(items) and cites == set(items),
            f"Citation mismatch or duplicate reference: {cites ^ set(items)}")
    print(f"Checked {len(labels)} labels and all {len(items)} bibliography entries.")


def compile_pdf(directory, data):
    (directory / "paper.tex").write_bytes(data)
    env = os.environ.copy()
    for key in ("TEXINPUTS", "TEXMFOUTPUT"):
        env.pop(key, None)
    # Midnight UTC on the manuscript date. Use a relative input name.
    env.update(SOURCE_DATE_EPOCH="1797120000", FORCE_SOURCE_DATE="1", TZ="UTC")
    command = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
               "-file-line-error", "-halt-on-error", "paper.tex"]
    previous = None
    for _ in range(5):
        run = subprocess.run(command, cwd=directory, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout[-3000:].decode(errors="replace"))
        state = tuple((directory / name).read_bytes() for name in ("paper.aux", "paper.out"))
        if state == previous:
            break
        previous = state
    else:
        raise SystemExit("Cross-references failed to converge")
    log = (directory / "paper.log").read_text(errors="replace")
    print(log.splitlines()[0].split(" (preloaded")[0])
    bad = re.findall(r"(?mi)^.*(?:Warning:|Underfull \\[hv]box|Overfull \\[hv]box|"
                     r"Missing character:|multiply defined|undefined references).*$", log)
    require(not bad, "\n".join(bad))
    return directory / "paper.pdf"


def check_pdf(pdf, tex):
    def read(*cmd):
        return subprocess.check_output(cmd, text=True)

    info = read("pdfinfo", pdf)
    require(re.search(r"^Author:\s+Jason Davies$", info, re.M), "Unexpected author")
    require(re.search(r"^Title:\s+A quarter-power bound for finite Pierce expansions$",
                      info, re.M), "Unexpected PDF title")
    urls = {line.split()[-1] for line in read("pdfinfo", "-url", pdf).splitlines()[1:]
            if line.strip()}
    expected = set(re.findall(r"\\(?:art|href|url){((?:https://|mailto:)[^}]+)}", tex))
    require(urls == expected and "mailto:jason@jasondavies.com" in urls,
            f"Unexpected external links: {urls ^ expected}")
    fonts = read("pdffonts", pdf).splitlines()[2:]
    require(fonts and all(line.split()[-5] == "yes" and "Type 3" not in line
                          for line in fonts), "Unembedded or Type 3 font")
    pages = read("pdftotext", "-layout", pdf, "-").split("\f")
    pages = [p for p in pages if p.strip()]
    require(pages and all("??" not in p and len(p.split()) > 40 for p in pages),
            "Check layout for empty pages and unresolved references")
    print(f"Checked {len(pages)} pages, {len(fonts)} embedded fonts and "
          f"{len(urls)} distinct external links.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-archive", action="store_true",
                        help="rebuild the source ZIP and compare with the local PDF")
    args = parser.parse_args()
    data = SOURCE.read_bytes()
    if args.check_archive:
        with zipfile.ZipFile(ARCHIVE) as archive:
            require(archive.namelist() == ["paper.tex"], "Unexpected archive entries")
            archive_data = archive.read("paper.tex")
            require(data == archive_data, "The TeX archive is stale")
            data = archive_data
    tex = data.decode("utf-8")
    check_text(tex)
    work = ROOT / "build"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        pdf = compile_pdf(Path(tmp), data)
        check_pdf(pdf, tex)
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        if args.check_archive:
            require(PDF.read_bytes() == pdf.read_bytes(),
                    "The archive did not reproduce the PDF. Check the TeX environment.")
            print(f"Archive reproduced the PDF byte for byte. SHA-256 {digest}")
        else:
            pdf.replace(PDF)
            print(f"Wrote paper/paper.pdf with SHA-256 {digest}")


if __name__ == "__main__":
    main()
