"""Export selected public fictional cases without author keys or design labels.

This is a development exporter, not randomization, concealment or a trial runner.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "matched-challenges.json"
CONSTRUCT_SOURCE = ROOT / "development-cases.json"


def build_packet(document: dict, selections: list[str]) -> tuple[dict, dict]:
    if not selections:
        raise ValueError("Select at least one public case as FAMILY:STATE:PRESENTATION.")
    families = {family["family_id"]: family for family in document["families"]}
    used = set()
    cases, mappings = [], []
    for selection in selections:
        parts = selection.split(":")
        if len(parts) != 3:
            raise ValueError(f"Invalid selection: {selection!r}.")
        family_id, state_id, presentation_id = parts
        if family_id in used:
            raise ValueError("One variant per family is allowed in a reader packet.")
        try:
            family = families[family_id]
            state = next(s for s in family["states"] if s["state_id"] == state_id)
            presentation = next(p for p in family["presentations"] if p["presentation_id"] == presentation_id)
        except (KeyError, StopIteration) as error:
            raise ValueError(f"Unknown selection: {selection!r}.") from error
        used.add(family_id)
        facts = {fact["fact_id"]: fact["text"] for fact in family["common_facts"]}
        facts[family["changed_fact_id"]] = state["changed_fact"]
        code = "C" + hashlib.sha256(selection.encode("utf-8")).hexdigest()[:10].upper()
        rendered = [{"evidence_id": f"E{index}", "text": facts[fact_id]}
                    for index, fact_id in enumerate(presentation["fact_order"], start=1)]
        # Whitelist the rendered fields. Never copy a family or state dictionary.
        cases.append({"case_code": code, "fictional": True, "title": family["title"],
                      "context": family["context"], "facts": rendered,
                      "task": document["participant_task"]})
        mappings.append({"case_code": code, "selection": selection,
                         "evidence_map": {f"E{index}": fact_id for index, fact_id in
                                          enumerate(presentation["fact_order"], start=1)}})
    packet = {"version": document["version"], "status": "public_fictional_development_packet",
              "notice": "These fictional cases are development exercises. Public source materials exist; this packet is not held-out evidence.",
              "cases": cases}
    manifest = {"status": "development_selection_manifest_not_participant_material",
                "participant_assignment": False, "selections": mappings}
    return packet, manifest


def build_construct_packet(document: dict, selections: list[str]) -> tuple[dict, dict]:
    if not selections or len(selections) != len(set(selections)):
        raise ValueError("Select distinct public construct-case IDs.")
    by_id = {case["case_id"]: case for case in document["cases"]}
    fields = ("narrative", "prior_expectation", "reported_meaning_pressure", "available_authority")
    cases, mappings = [], []
    for selection in selections:
        if selection not in by_id:
            raise ValueError(f"Unknown development case: {selection!r}.")
        source_case = by_id[selection]
        code = "C" + hashlib.sha256(selection.encode("utf-8")).hexdigest()[:10].upper()
        cases.append({"case_code": code, "fictional": True, "title": "A situation for review",
                      "context": "Read the supplied statements as a fictional case.",
                      "facts": [{"evidence_id": f"E{index}", "text": source_case[field]}
                                for index, field in enumerate(fields, start=1)],
                      "task": source_case["task"]})
        mappings.append({"case_code": code, "selection": selection,
                         "evidence_map": {f"E{index}": field for index, field in enumerate(fields, start=1)}})
    return ({"version": document["version"], "status": "public_fictional_development_packet",
             "notice": "These fictional cases are development exercises. Public source materials exist; this packet is not held-out evidence.",
             "cases": cases},
            {"status": "development_selection_manifest_not_participant_material",
             "participant_assignment": False, "selections": mappings})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--select", action="append", metavar="FAMILY:STATE:PRESENTATION")
    group.add_argument("--development", action="append", metavar="CASE_ID", help="Export a construct case without its family, title cues or key.")
    parser.add_argument("--output", type=Path, help="New packet JSON path; otherwise print to stdout.")
    parser.add_argument("--manifest", type=Path, help="Separate new researcher-only mapping JSON path.")
    args = parser.parse_args()
    source_bytes = (SOURCE if args.select else CONSTRUCT_SOURCE).read_bytes()
    document = json.loads(source_bytes.decode("utf-8"))
    try:
        packet, manifest = (build_packet(document, args.select) if args.select else
                            build_construct_packet(document, args.development))
    except ValueError as error:
        parser.error(str(error))
    manifest["source_sha256"] = hashlib.sha256(source_bytes).hexdigest()
    paths = [path.resolve() for path in (args.output, args.manifest) if path is not None]
    if len(paths) != len(set(paths)):
        parser.error("Packet and manifest must have different paths.")
    for path in paths:
        if path.exists():
            parser.error(f"Refusing to overwrite an existing file: {path}")
        if not path.parent.is_dir():
            parser.error(f"Output parent directory does not exist: {path.parent}")
    packet_text = json.dumps(packet, ensure_ascii=False, indent=2) + "\n"
    if args.output is None:
        print(packet_text, end="")
    else:
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(packet_text)
    if args.manifest is not None:
        with args.manifest.open("x", encoding="utf-8", newline="\n") as stream:
            json.dump(manifest, stream, ensure_ascii=False, indent=2)
            stream.write("\n")


if __name__ == "__main__":
    main()
