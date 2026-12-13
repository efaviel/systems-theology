"""Fetch the three upstream datasets for TextLogic, without cloning other projects."""

import argparse
from pathlib import Path
import re
import shutil
import tempfile
from urllib.request import urlopen
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "macula-greek": ("8423afe47b9e8f24b7772e808af45c7159a6fe7e",
                     r"SBLGNT/lowfat/[0-9A-Za-z_.-]+\.xml",
                     "sources/door43/figures-of-speech/UTN-figures-of-speech-NT.tsv"),
    "macula-hebrew": ("47db250bd55d0d8577f2a94fba114ef16c35b23c",
                      r"WLC/lowfat/[0-9A-Za-z_.-]+\.xml",
                      "sources/door43/UTN-figures-of-speech-OT.tsv"),
    "speaker-quotations": ("b09e308a3a1aafdb7d6c75baf0fe2a31d61601da",
                           r"alignment-quotations-clear\.tsv", "Clear-Aligned-Projections.tsv"),
}


def fetch(cache, name):
    rev, pattern, extra = SOURCES[name]
    dest = cache / name
    origin = f"github.com/Clear-Bible/{name} commit {rev}"
    if dest.exists():
        marker = dest / "SOURCE.txt"
        if (marker.is_file() and marker.read_text("utf-8").splitlines()[:1] == [origin]
                and (dest / extra).is_file() and (dest / "LICENSE.md").is_file()):
            print(f"Using {name} from {dest}")
            return
        raise SystemExit(f"{dest} already exists. Choose an empty --cache directory.")
    print(f"Downloading {name} from Clear Bible", flush=True)
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        data = Path(tmp) / "source.zip"
        url = f"https://codeload.github.com/Clear-Bible/{name}/zip/{rev}"
        with urlopen(url, timeout=180) as source, data.open("xb") as out:
            shutil.copyfileobj(source, out)
        staging = Path(tmp) / name
        found = 0
        with ZipFile(data) as archive:
            for item in archive.infolist():
                prefix = f"{name}-{rev}/"
                if not item.filename.startswith(prefix):
                    continue
                path = item.filename[len(prefix):]
                if name == "speaker-quotations":
                    path = path.removeprefix("tsv/")
                if re.fullmatch(pattern, path):
                    found += 1
                elif path not in (extra, "LICENSE.md"):
                    continue
                target = staging / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.open(item) as source, target.open("xb") as out:
                    shutil.copyfileobj(source, out)
        if not found or not (staging / extra).is_file() or not (staging / "LICENSE.md").is_file():
            raise SystemExit(f"Expected inputs missing from {name}. Check the upstream file layout.")
        (staging / "SOURCE.txt").write_text(origin + "\n", encoding="utf-8")
        staging.rename(dest)
        print(f"Prepared {found} input files plus supporting data from {name}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=ROOT / "build/sources")
    cache = parser.parse_args().cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    for dataset in SOURCES:
        fetch(cache, dataset)
