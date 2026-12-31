"""Prepare a local review copy of selected working papers. This never publishes."""

import argparse
import json
import re
import shutil
import subprocess
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPERS = ROOT / "papers"
LIBRARY = "https://github.com/efaviel/systems-theology/blob/main/"

# Include only the supporting files selected for readers. Do not sweep up
# submission notes, local datasets or output from previous builds.
SUPPORT = {
    "kemeny-conjecture-3-13": ["KemenyEquality.lean"],
    "causal-set-higher-decks": ["five_deck.py"],
    "quantum-binary-records-ports": ["check_rows.py"],
    "grounding-gl-modal-collapse": [],
    "goodhart-comonotonicity-minimax-hall": ["TurnsProof"],
    "computational-biblical-philology-sheaves": ["jeremiah.py"],
    "frankl-four-set-threshold": ["FourSetProof", "FourSetResults.lean", "check_four_set_tables.py"],
    "lossless-repeated-reports": [
        "RepeatedReportProof", "ReportResults.lean", "complexity.py",
        "deck_design.py", "examples.py", "sensor.py",
    ],
}


def project_files(project: Path) -> list[str]:
    """Use tracked Lean sources only, excluding Lake's local dependencies."""
    output = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=project, encoding="utf-8",
    )
    sources = output.rstrip("\0").split("\0")
    if not sources[0]:
        raise ValueError(f"No tracked Lean sources under {project}")
    return ["README.md", "lakefile.toml", "lean-toolchain", *sources]


def select(slug: str, articles: bool, bibliography: list[str]):
    source = PAPERS / slug
    data = json.loads((source / "metadata.json").read_text(encoding="utf-8"))
    if data["slug"] != slug:
        raise ValueError(f"Check metadata in {source}")
    files = ["main.tex", "paper.pdf", "declarations.txt"]
    for name in SUPPORT[slug]:
        if name.endswith("Proof"):
            files.extend(f"{name}/{item}" for item in project_files(source / name))
            files.append("Proof-dependencies.txt")
        else:
            files.append(name)
    if not articles:
        data.pop("article", None)
    if "article" in data:
        files.extend(["article.tex", "article.pdf"])

    locations = [f"/papers/{slug}/", *(record["url"] for record in data.get("archives", []))]
    citations = [
        entry for entry in bibliography
        if any(location and location in entry for location in locations)
        and ("article.pdf" not in entry or "article" in data)
    ]
    if len(citations) != (2 if "article" in data else 1):
        raise ValueError(f"Check the selected citations for {slug}")
    for item in files:
        path = source / item
        if not path.is_file() or not path.stat().st_size or path.resolve() != path:
            raise ValueError(f"Expected a nonempty local file at {path}")
    return data, files, citations


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="+", choices=SUPPORT, metavar="SLUG",
                        help="one or more paper folders: " + ", ".join(SUPPORT))
    parser.add_argument("--articles", action="store_true",
                        help="include focused articles where available")
    args = parser.parse_args()
    bibliography = re.split(r"\n(?=@)", (PAPERS / "CITATIONS.bib").read_text(encoding="utf-8"))
    selected = [select(slug, args.articles, bibliography) for slug in dict.fromkeys(args.papers)]

    destination = ROOT / "build" / "paper-releases" / datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    if destination.resolve() != destination:
        raise ValueError(f"Review folder must stay inside this checkout: {destination}")
    catalog = [
        "# Selected working papers", "",
        "[Citations](../CITATIONS.bib) · [Reuse](../LICENSE.md)", "",
    ]
    citations = []
    for data, files, entries in selected:
        slug = data["slug"]
        source = PAPERS / slug
        target = destination / "papers" / slug
        target.mkdir(parents=True)
        for item in files:
            (target / item).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / item, target / item)
        (target / "metadata.json").write_text(
            json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8",
        )
        guide = (source / "README.md").read_text(encoding="utf-8")
        guide = guide.replace("](../../", f"]({LIBRARY}research/")
        guide = guide.replace("](../CITATIONS.bib)", "](../../CITATIONS.bib)")
        guide += "\n## Release records\n\n[Formal statements](declarations.txt)"
        if "Proof-dependencies.txt" in files:
            guide += " · [Proof dependencies](Proof-dependencies.txt)"
        guide += "\n"
        row = f"* [{data['title']}]({slug}/paper.pdf) · [Source and examples]({slug}/README.md)"
        if "article" in data:
            row += f" · [Focused article]({slug}/article.pdf) · [Article source]({slug}/article.tex)"
            if slug == "computational-biblical-philology-sheaves":
                row += " (requires the Oxford University Press authoring template)"
        (target / "README.md").write_text(guide, encoding="utf-8")
        catalog.append(row)
        citations.extend(entry.strip() for entry in entries)

    (destination / "papers" / "README.md").write_text("\n".join(catalog) + "\n", encoding="utf-8")
    (destination / "CITATIONS.bib").write_text("\n\n".join(citations) + "\n", encoding="utf-8")
    shutil.copyfile(ROOT.parent / "LICENSE-CODE", destination / "LICENSE-CODE")
    license_text = (ROOT.parent / "LICENSE.md").read_text(encoding="utf-8")
    license_text = re.sub(r"\]\((research/|LICENSES/)", rf"]({LIBRARY}\1", license_text)
    (destination / "LICENSE.md").write_text(license_text, encoding="utf-8")
    print(destination / "papers" / "README.md")


if __name__ == "__main__":
    main()
