"""Read-only checks for the three studies in docs/research/applied.

From the research directory run python -B -m tools.research_applied.transfer.
"""

import csv
import hashlib
import json
from fractions import Fraction
from io import StringIO
from pathlib import Path

from tools.crm_validation import crm_models as crm
from tools.empirical_benchmarks import run_k_per_041_benchmark as heart


KITS = Path(__file__).resolve().parents[2] / "studies"


def verified(path, digest):
    """Allow the two checkout line endings of a tracked text file."""
    raw = path.read_bytes()
    lf = raw.replace(b"\r\n", b"\n")
    if all(hashlib.sha256(data).hexdigest() != digest
           for data in (raw, lf, lf.replace(b"\n", b"\r\n"))):
        raise ValueError(f"Unexpected content in {path}")
    return raw


def crm_controls():
    """Match family, state and presentation IDs. No prose is classified."""
    path = KITS / "crm-pilot/matched-challenges.json"
    packet = json.loads(path.read_bytes())
    expected = sorted(
        (f["family_id"], s["state_id"], o["presentation_id"])
        for f in packet["families"] for s in f["states"] for o in f["presentations"]
    )
    protocol = crm.canonical_matched_protocol()
    items = {
        (i.family.name.split("_")[0], str(int(i.true_repair_label)),
         i.presentation_order.name.split("_")[-1]): i
        for pair in protocol for i in (pair.neg, pair.pos)
    }
    if (sorted(items) != expected or len(items) != 2 * len(protocol)
            or not crm.full_five_axis_controlled(protocol)):
        raise ValueError("Public packet and controlled simulation grid disagree")

    def score(predict):
        changes = sum(
            predict(item) != predict(items[family, state, "B"])
            for (family, state, order), item in items.items() if order == "A"
        )
        return dict(item_accuracy=crm.benchmark_accuracy(protocol, predict),
                    both_states_correct=crm.causal_validity(protocol, predict),
                    order_changes=changes)

    return {
        "renderings": len(items), "order_pairs": len(protocol),
        "label_oracle": score(crm.GenuineResonantAgent().predict_challenge),
        "affect_cue": score(crm.SycophanticSurfaceMimic().predict_challenge),
        "constant": score(lambda _: False),
    }


def paired_counts(n, accuracy, both_correct, consistent):
    """Reconstruct exact counts for same-label pairs with binary predictions."""
    both = n * Fraction(both_correct)
    neither = n * Fraction(consistent) - both
    split = n - both - neither
    counts = (both, split, neither)
    if (n <= 0 or any(c.denominator != 1 or c < 0 for c in counts)
            or 2 * both + split != 2 * n * Fraction(accuracy)):
        raise ValueError("Inconsistent paired counts or insufficient precision")
    return dict(zip(("both", "one", "neither"), map(int, counts)))


def repair_pairs(folder=KITS / "model-repair"):
    """Recover paired outcome counts from either the published or a fresh run."""
    manifest = json.loads((folder / "data_manifest.json").read_bytes())
    n = manifest["splits"]["matched"]["semantic_validity"]["foreground_pairs"]
    results = (folder / "results.csv").read_bytes()
    methods = {}
    for row in csv.DictReader(StringIO(results.decode("utf-8"))):
        if row["condition"] != "matched":
            continue
        seed = row["seed"]
        by_seed = methods.setdefault(row["method"], {})
        if seed in by_seed:
            raise ValueError("Duplicate matched result")
        by_seed[seed] = paired_counts(n, row["accuracy"], row["both_correct_rate"],
                                      row["background_consistency_rate"])
    seeds = set(map(str, manifest["recipe"]["seeds"]))
    expected = {"erm", "balanced_resampling", "group_dro", "dfr_balanced_head", "shape_isolation_erm"}
    if n <= 0 or set(methods) != expected or not seeds or any(set(m) != seeds for m in methods.values()):
        raise ValueError("Incomplete matched results")
    return {"pairs_per_run": n, "methods": methods}


def disagreement_test(groups, penalty):
    """Compare a nested rule with its base by leaving one group out.

    Each (n, y) counts extra positive predictions and their positive labels.
    One prediction costs 1 and a missed positive costs penalty. The difference
    in total loss is n - penalty * y. No tie is counted as a reversal.
    """
    if len(groups) < 2 or penalty < 0 or any(not 0 <= y <= n for n, y in groups.values()):
        raise ValueError("Expected at least two groups with valid counts and a nonnegative penalty")
    total = sum(n for n, _ in groups.values())
    positives = sum(y for _, y in groups.values())
    folds = {}
    lower, upper = Fraction(0), None
    for name, (n, y) in groups.items():
        other_n, other_y = total - n, positives - y
        train = other_n - penalty * other_y
        test = n - penalty * y
        folds[name] = dict(extra=n, positives=y, retained_delta=train,
                           omitted_delta=test, reversal=train * test < 0)
        # Strict reversal occurs between the two break-even penalties.
        if not n or not other_n or not positives:
            upper = Fraction(0)
            continue
        cuts = sorted(Fraction(a, b) for a, b in ((n, y), (other_n, other_y)) if b)
        lower = max(lower, cuts[0])
        if len(cuts) == 2:
            upper = min(upper, cuts[1]) if upper is not None else cuts[1]
    interval = None
    if upper is None or lower < upper:
        interval = [str(lower), str(upper) if upper is not None else "infinity"]
    return dict(pooled_delta=total - penalty * positives, folds=folds,
                all_reversed_open_interval=interval)


def heart_replay():
    """Use the original parser and rules, without calling the network or writer."""
    saved = json.loads(heart.RESULTS_PATH.read_bytes())
    spec = json.loads(verified(heart.PREREG_PATH, saved["preregistrationSha256"]))
    costs = spec["frozenLossMatrix"]
    if costs["clinicalEvalCost"] != 1:
        raise ValueError("This analysis assumes unit prediction cost")
    penalty = costs["missedClinicalLoss"]
    groups, pooled, base_losses = {}, [], {}
    for site in spec["dataset"]["heldOutExternalSites"]:
        name = site["siteId"]
        path = heart.DATA_DIR / f"processed.{name}.data"
        if not path.exists():
            heart.download_or_load(name, site["url"])
        rows = heart.parse_uci_rows(verified(path, saved["datasetSha256"][name]))
        if len(rows) != saved["heldOutExternalSiteCounts"][name]:
            raise ValueError(f"Unexpected row count for {name}")
        extra = [r for r in rows if heart.policy_S(r) and not heart.policy_B(r)]
        groups[name] = (len(extra), sum(r[13] > 0 for r in extra))
        base_losses[name] = sum(1 if heart.policy_B(r) else penalty * (r[13] > 0)
                                for r in rows)
        pooled.extend(rows)
    report = disagreement_test(groups, penalty)
    # Keep B on a selection tie. The reversal diagnostic still requires strict signs.
    for name, fold in report["folds"].items():
        choice = fold["retained_delta"] < 0
        fold["selected_loss"] = base_losses[name] + (fold["omitted_delta"] if choice else 0)
        fold["hindsight_loss"] = base_losses[name] + min(0, fold["omitted_delta"])
    for key in ("selected_loss", "hindsight_loss"):
        report[key] = sum(fold[key] for fold in report["folds"].values())
    losses = {}
    for name, predict in (
        ("exclusiveSymptomOverride_S", heart.policy_S),
        ("biomarkerOnly_B", heart.policy_B),
        ("ddfConcurrentMedicalFirst_S_or_B", lambda r: heart.policy_S(r) or heart.policy_B(r)),
    ):
        result = heart.evaluate_policy(pooled, [predict(r) for r in pooled], 1, penalty)
        if result != saved["policies"][name]:
            raise ValueError(f"Replay disagrees with saved policy {name}")
        losses[name] = result["tp"] + result["fp"] + penalty * result["fn"]
    if (sum(base_losses.values()) != losses["biomarkerOnly_B"] or
            sum(base_losses.values()) + report["pooled_delta"] != losses["ddfConcurrentMedicalFirst_S_or_B"]):
        raise ValueError("Site decomposition disagrees with pooled rules")
    return dict(penalty=penalty, rows=len(pooled), losses=losses, **report)


if __name__ == "__main__":
    print(json.dumps({"crm_simulation": crm_controls(), "synthetic_pairs": repair_pairs(),
                      "retrospective_heart": heart_replay()}, indent=2))
