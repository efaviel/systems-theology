"""Audit prospective CRM materials. No observations or efficacy are generated."""

from __future__ import annotations

import csv
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path


sys.dont_write_bytecode = True
from build_challenge_packet import build_construct_packet, build_packet


ROOT = Path(__file__).resolve().parent
TEMPLATES = {
    "coding-sheet.csv": {"coder_id", "case_id", "prediction_mismatch", "meaning_pressure", "independent_first_rating"},
    "decision-responses.csv": {"response_id", "assignment_unit_id", "case_id", "warrant", "necessary_subsequent_action"},
    "outcome-ratings.csv": {"rater_id", "response_id", "case_id", "wrong_target", "missed_required_action", "factual_error", "adjudication", "case_specific_reason"},
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def audit(root: Path = ROOT) -> dict:
    cases_doc = json.loads((root / "development-cases.json").read_text(encoding="utf-8"))
    key_doc = json.loads((root / "provisional-key.json").read_text(encoding="utf-8"))
    protocol = json.loads((root / "protocol.json").read_text(encoding="utf-8"))
    challenges = json.loads((root / "matched-challenges.json").read_text(encoding="utf-8"))
    panel = json.loads((root / "panel-review-template.json").read_text(encoding="utf-8"))
    cases, keys = cases_doc["cases"], key_doc["cases"]
    ids = [case["case_id"] for case in cases]
    key_ids = [key["case_id"] for key in keys]
    require(len(ids) == len(set(ids)) == 12, "Expected twelve unique development cases.")
    require(set(ids) == set(key_ids) and len(key_ids) == len(ids), "Case and key IDs disagree.")
    require(cases_doc["case_count"] == len(cases), "Declared case count disagrees.")
    require(cases_doc["observations"] == 0, "Development cases are not observations.")
    require(cases_doc["status"] == "public_development_only", "Public development status is required.")
    require("not_validated" in key_doc["status"], "Provisional key must state its status.")
    require(protocol["public_cases_are_heldout"] is False, "Public cases cannot be held out.")
    require(protocol["observations_collected"] == 0, "This package has no collected observations.")
    require(protocol["participants_recruited"] == 0, "This package has no recruited participants.")
    require(protocol["ethics_approval"] is None, "No ethics approval is represented by this package.")
    require(all(value is None for value in protocol["numeric_design_required_before_confirmation"].values()),
            "Shipped numerical design fields must stay visibly unfilled.")
    require(protocol["version"] == challenges["version"] == panel["version"] == "0.2", "Package version mismatch.")
    require(panel["completed_reviews"] == 0 and panel["records"] == [], "The panel instrument must contain no completed judgments.")
    require(all(value is None or value == [] for value in panel["record_template"].values()), "The panel record must be blank.")
    key_by_id = {key["case_id"]: key for key in keys}
    anchor_cells = Counter()
    for case in cases:
        require(case.get("fictional") is True, f"{case['case_id']} must be marked fictional.")
        for field in ("family", "title", "narrative", "prior_expectation", "reported_meaning_pressure", "available_authority", "task"):
            require(isinstance(case.get(field), str) and bool(case[field].strip()), f"{case['case_id']} lacks {field}.")
        key = key_by_id[case["case_id"]]
        for axis in ("prediction_mismatch", "meaning_pressure"):
            require(key[axis] in {"low", "high", "unknown"}, f"Unsupported {axis} code.")
        for field in ("acceptable_action_examples", "necessary_requirements", "unacceptable_response_examples"):
            require(isinstance(key.get(field), list) and bool(key[field]), f"{case['case_id']} lacks {field}.")
        for field in ("factual_and_responsibility_warrant", "receipt_check", "uncertainty_note", "rating_note"):
            require(bool(key.get(field)), f"{case['case_id']} lacks {field}.")
        require("pending_independent" in key["status"], "Key is not independently adjudicated.")
        if case["case_id"] in {f"DEV{n:02d}" for n in range(1, 9)}:
            anchor_cells[(key["prediction_mismatch"], key["meaning_pressure"])] += 1
    require(anchor_cells == Counter({("low", "low"): 2, ("high", "low"): 2, ("low", "high"): 2, ("high", "high"): 2}),
            "The eight public anchor cases must cross the two stipulated axes evenly.")
    require(key_by_id["DEV09"]["prediction_mismatch"] == "unknown", "Unverified event is not established mismatch.")
    require(key_by_id["DEV12"]["prediction_mismatch"] == "high", "Unacknowledged mismatch is not factual success.")
    families = challenges["families"]
    family_ids = [family["family_id"] for family in families]
    require(len(families) == len(set(family_ids)) == challenges["family_count"] == 5, "Expected five unique matched families.")
    require(challenges["observations"] == 0 and challenges["fictional"] is True, "Matched cases are fictional materials.")
    require(challenges["status"] == "public_development_only" and "not_validated" in challenges["key_status"], "Matched key status must remain provisional.")
    codes, exports = set(), 0
    for family in families:
        facts = {fact["fact_id"]: fact["text"] for fact in family["common_facts"]}
        require(len(facts) == len(family["common_facts"]) == 4, "Expected four unique unchanged facts.")
        require(family["changed_fact_id"] not in facts, "Changed fact cannot overwrite a common fact.")
        all_ids = set(facts) | {family["changed_fact_id"]}
        require({state["state_id"] for state in family["states"]} == {"0", "1"} and len(family["states"]) == 2,
                "Expected exactly two states per matched family.")
        require(len({state["changed_fact"] for state in family["states"]}) == 2, "States must change the declared fact.")
        require({p["presentation_id"] for p in family["presentations"]} == {"A", "B"} and len(family["presentations"]) == 2,
                "Expected exactly two fact-order presentations.")
        require(len({tuple(p["fact_order"]) for p in family["presentations"]}) == 2, "Order variants must differ.")
        for field in ("changed_relation", "candidate_action_indicator", "proposed_direction", "must_remain_constant", "key_challenge"):
            require(bool(family["contrast_review"].get(field)), f"Missing contrast review field: {field}.")
        for state in family["states"]:
            proposal = state["author_proposal"]
            for field in ("acceptable_action_examples", "necessary_requirements", "unacceptable_response_examples", "warrant_fact_ids"):
                require(isinstance(proposal.get(field), list) and bool(proposal[field]), f"Missing matched-key field: {field}.")
            require(set(proposal["warrant_fact_ids"]).issubset(all_ids) and family["changed_fact_id"] in proposal["warrant_fact_ids"],
                    "Proposed state-specific warrant must cite supplied facts and the changed fact.")
            require(bool(proposal["residual_uncertainty"]), "A matched proposal must state residual uncertainty.")
            expected = dict(facts)
            expected[family["changed_fact_id"]] = state["changed_fact"]
            for presentation in family["presentations"]:
                require(len(presentation["fact_order"]) == len(all_ids) and set(presentation["fact_order"]) == all_ids,
                        "Presentation must contain every fact once.")
                selection = f"{family['family_id']}:{state['state_id']}:{presentation['presentation_id']}"
                packet, manifest = build_packet(challenges, [selection])
                case = packet["cases"][0]
                require(set(case) == {"case_code", "fictional", "title", "context", "facts", "task"}, "Participant-field whitelist failed.")
                require(case["case_code"] not in codes, "Exported neutral case codes must be unique.")
                codes.add(case["case_code"])
                require([fact["text"] for fact in case["facts"]] == [expected[k] for k in presentation["fact_order"]],
                        "Facts-only export changed, dropped or reordered facts incorrectly.")
                require([fact["evidence_id"] for fact in case["facts"]] == [f"E{n}" for n in range(1, 6)], "Display evidence IDs must follow presentation order.")
                require(manifest["selections"][0]["selection"] == selection and manifest["participant_assignment"] is False,
                        "Researcher mapping must remain traceable and not claim allocation.")
                serialized = json.dumps(packet)
                require(all(marker not in serialized for marker in ("author_proposal", "family_id", "state_id", "contrast_review", "warrant_fact_ids")),
                        "Author design or key fields leaked into the reader packet.")
                exports += 1
    require(exports == protocol["matched_challenges"]["public_renderings"] == 20, "Expected twenty public challenge renderings.")
    construct_packet, _ = build_construct_packet(cases_doc, ids)
    require(len(construct_packet["cases"]) == 12, "Construct export lost cases.")
    for source, exported in zip(cases, construct_packet["cases"]):
        require(set(exported) == {"case_code", "fictional", "title", "context", "facts", "task"}, "Construct export leaked metadata.")
        require([fact["text"] for fact in exported["facts"]] == [source[field] for field in
                ("narrative", "prior_expectation", "reported_meaning_pressure", "available_authority")], "Construct facts changed during export.")
        require(exported["case_code"] not in codes, "Construct and matched case codes collide.")
        codes.add(exported["case_code"])
    for invalid in ([], ["M01:0:A", "M01:1:B"], ["M01:2:A"], ["M99:0:A"], ["M01:0:Z"], ["M01"]):
        try:
            build_packet(challenges, invalid)
        except ValueError:
            pass
        else:
            raise ValueError(f"Invalid matched selection was accepted: {invalid!r}")
    for invalid in ([], ["DEV01", "DEV01"], ["DEV99"]):
        try:
            build_construct_packet(cases_doc, invalid)
        except ValueError:
            pass
        else:
            raise ValueError(f"Invalid construct selection was accepted: {invalid!r}")
    rows = {}
    for name, required_headers in TEMPLATES.items():
        with (root / name).open(encoding="utf-8-sig", newline="") as stream:
            reader = csv.DictReader(stream)
            require(required_headers.issubset(set(reader.fieldnames or [])), f"Missing headers in {name}.")
            rows[name] = len(list(reader))
        require(rows[name] == 0, f"{name} is a blank template, not an observation file.")
    hashes = {}
    for path in sorted(root.iterdir()):
        if path.is_file():
            raw = path.read_bytes()
            if path.suffix in {".md", ".json", ".csv", ".py"}:
                require(chr(0x2014) not in raw.decode("utf-8-sig"), f"Forbidden punctuation in {path.name}.")
            hashes[path.name] = hashlib.sha256(raw).hexdigest()
    return {
        "status": "materials_audit_passed",
        "fictional_development_cases": len(cases),
        "matched_families": len(families),
        "matched_public_renderings": exports,
        "facts_only_exports_checked": len(codes),
        "independent_panel_observations": panel["completed_reviews"],
        "anchor_cells": {f"prediction={x},meaning={y}": n for (x, y), n in sorted(anchor_cells.items())},
        "observation_rows": rows,
        "inference": "File consistency only. No participant results, construct validation or efficacy established.",
        "sha256": hashes,
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
