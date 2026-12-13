"""Build the portable reading kit from the published upstream datasets."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
SOURCES = BUILD / "sources"
KIT = BUILD / "textlogic.zip"
# Defense in depth. None of these fields belongs in the reading copy.
EXCLUDED = re.compile(rb"(?i)\t(?:ln|domain|sdbh|lexdomain|coredomain|contextualdomain|fig|figv|figg)=")


def run(script, *args):
    subprocess.run([sys.executable, "-I", ROOT / "pipeline" / script, *args], check=True)


def check_words(rows):
    guide = (ROOT / "PASSAGES.md").read_text("utf-8")
    words = re.findall(r"### Word (\d+)\s+\*\*[^\n]+?`([^`]+)` · `reader/([^`]+)`, line (\d+)", guide)
    if not words or len(words) != guide.count("### Word "):
        raise ValueError("Every cited word needs a location and source ID")
    for wid, ref, path, number in words:
        fields = rows[path].decode("utf-8").splitlines()[int(number) - 1].split("\t")
        if f"id={wid}" not in fields or f"ref={ref}" not in fields:
            raise ValueError(f"Check {wid} in {path} against PASSAGES.md")
    print(f"Checked all {len(words)} source words.")


def package(reader, destination):
    # Only include named data fields from a fresh run. The research corpus and
    # independent local overlays never enter the archive.
    files = {"README.md": (ROOT / "READING-DATA.md").read_bytes(),
             "Glyssen-MIT.txt": (ROOT.parents[3] / "LICENSES/Glyssen-MIT.txt").read_bytes()}
    for lang, expected in (("hbo", 39), ("grc", 27)):
        books = sorted((reader / lang).glob("*.tlr"))
        if len(books) != expected:
            raise ValueError(f"Expected {expected} books for {lang}, found {len(books)}")
        for path in books:
            data = path.read_bytes()
            if not data.startswith(f"#tlr 1\t{lang}\tmacula-".encode()) or b"\tqd=" not in data:
                raise ValueError(f"Missing tree or quotation data in {path.name}")
            if EXCLUDED.search(data) or (lang == "hbo" and b"\tgloss=" in data):
                raise ValueError(f"Excluded field in {path.name}")
            files[f"{lang}/{path.name}"] = data
    check_words(files)
    with ZipFile(destination, "w") as kit:
        for name, data in sorted(files.items()):
            entry = ZipInfo("reader/" + name)
            entry.external_attr = 0o100644 << 16
            kit.writestr(entry, data.replace(b"\r\n", b"\n"), compress_type=ZIP_DEFLATED, compresslevel=6)
    print(f"Packaged 66 books in {destination.name}.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--offline", action="store_true", help="Reuse the inputs in build/sources")
    args = ap.parse_args()
    BUILD.mkdir(exist_ok=True)
    if not args.offline:
        run("fetch_sources.py")
    with TemporaryDirectory(dir=BUILD) as folder:
        tmp = Path(folder)
        reader = tmp / "reader"
        run("ingest_macula.py", "corpus", "--cache", SOURCES, "--out", reader)
        run("attach_quotes.py", "--corpus", reader, "--quotes", SOURCES / "speaker-quotations")
        package(reader, tmp / KIT.name)
        (tmp / KIT.name).replace(KIT)
    print("Extract build/textlogic.zip to open the reading tables.")


if __name__ == "__main__":
    main()

