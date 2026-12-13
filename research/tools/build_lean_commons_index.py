#!/usr/bin/env python3
"""Build a unified, searchable SQLite + FTS5 index across all three Apache-2.0
external Lean 4 sources on E: (formal-papers/PaperLib, pequalnp-proofs, and
open-math-agents), mapped directly onto DDF's 12 Reality Strata and core
cross-domain research topics.

Default database output: E:\\lean-commons-index\\commons.db
Summary JSON output:     E:\\lean-commons-index\\summary.json
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
import time
from typing import Any

DB_DIR = Path(r"E:\lean-commons-index")
DB_PATH = DB_DIR / "commons.db"
SUMMARY_PATH = DB_DIR / "summary.json"

FORMAL_PAPERS_ROOT = Path(r"E:\formal-papers\PaperLib")
PEQUALNP_ROOT = Path(r"E:\pequalnp-proofs\lean\PEqualNP")
OMA_ROOT = Path(r"E:\open-math-agents")

DECL_RE = re.compile(
    r"^(?:@\S+\s+)*(?:private\s+|protected\s+|noncomputable\s+|public\s+|meta\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_.'`]*)",
    re.MULTILINE,
)
SORRY_RE = re.compile(r"\bsorry\b")
MEGA_RE = re.compile(r"@\[megatheorem|megatheoremAx")
HEADING_RE = re.compile(r"^#\s+(.+)$", re.MULTILINE)
DOC_BLOCK_RE = re.compile(r"/-[!-](.*?)-/", re.DOTALL)

# Topic keyword rules mapping external Lean modules into DDF research tracks
TOPIC_RULES: list[tuple[str, re.Pattern[str]]] = [
    ("dp_privacy_crypto", re.compile(r"differentialprivacy|privacy|renyidp|laplacemechanism|gaussianmechanism|cryptograph|zeroknowledge|zk|leakage|tradeofffunction|momentsaccountant", re.I)),
    ("persuasion_econ_games", re.compile(r"persuasion|gametheory|auction|myerson|nash|equilibrium|mechanism|voting|socialchoice|arrow|shapley|bargain|coalition|cooperativegame|replicator|matchingmarket|stablematching", re.I)),
    ("probability_copula_ot", re.compile(r"copula|sklar|wasserstein|optimaltransport|kantorovich|coupling|frechet|hoeffding|martingale|optimalstopping|ville|eprocess|concentration|largedev|ergodic|markovchain|markovprocess", re.I)),
    ("statistics_clinical_ci", re.compile(r"clopperpearson|confidence|anytimevalid|hypothesistest|minimax|conformal|bayesian|survival|causal|surrogate|estimation|decisiontheory|sequential|twoSample|roc|calibration", re.I)),
    ("information_entropy_kl", re.compile(r"informationtheory|entropy|kullbackleibler|fdivergence|renyi|fisherinformation|mutualinformation|channelcapacity|channelcoding|sourcecoding|ratedistortion|blackwell|pinsker|fano|shannon", re.I)),
    ("dynamics_traps_control", re.compile(r"dynamics|attractor|bifurcation|lyapunov|fixedpoint|contraction|banach|homeostasis|control|bellman|stochasticcontrol|markovgame|escaperate|intervalmap|chaos|sharkovsky|kuramoto|synchroniz", re.I)),
    ("linear_substructural_logic", re.compile(r"linearlogic|substructural|phasespace|imell|mall|sequent|prooftheory|lambdacalculus|monad|effect|categorytheory", re.I)),
    ("modal_ontology_logic", re.compile(r"modal|kripke|bisimulation|temporal|teamsemantics|firstorder|modeltheory|godel|tarski|lob|incompleteness|ultrafilter|nonclassical|intuitionistic|fuzzy", re.I)),
    ("quantum_contextuality", re.compile(r"contextuality|kochenspecker|quantum|entanglement|vonneumann|cstar|unitarydesign|bellinequality|cloning|petz|choi|kraus|channel", re.I)),
    ("complexity_ai_alignment", re.compile(r"pequalnp|metacomplexity|circuitlowerbounds|proofcomplexity|kolmogorov|computability|polytime|turing|branchingprogram|expander|pacbayes|generalization|vc|rademacher|neural|approximation|goodhart", re.I)),
    ("causal_sets_posets", re.compile(r"poset|causalset|lattice|order|antichain|dilworth|sperner|hasse|intervalorder|partialorder|rank|grading", re.I)),
    ("graph_combinatorics_matching", re.compile(r"matching|hall|expander|cheeger|spectral|laplacian|ramsey|coloring|chromatic|lovasz|hypergraph|hittingset|phylogeny|tree|stemma|matroid|combinatorics", re.I)),
    ("optimization_control", re.compile(r"optimization|convex|duality|lagrangian|minimax|linearprogramming|onlineconvex|ftrl|regret|bandit|monotoneoperator", re.I)),
    ("geometry_physics_spacetime", re.compile(r"lorentz|minkowski|spacetime|relativity|geodesic|riemann|manifold|hamiltonian|symplectic|liouville|thermodynamic|boltzmann|ising|spinglass|percolation|pde|spde", re.I)),
]

# Map topics to DDF's 12 canonical Reality Strata
TOPIC_TO_STRATA: dict[str, list[str]] = {
    "dp_privacy_crypto": ["s01_logicEpistemics", "s09_institutionsGovernance"],
    "persuasion_econ_games": ["s08_economicsAllocative", "s09_institutionsGovernance"],
    "probability_copula_ot": ["s01_logicEpistemics", "s02_quantumInformation"],
    "statistics_clinical_ci": ["s01_logicEpistemics", "s05_biologyHomeostasis", "s06_mindAgency"],
    "information_entropy_kl": ["s02_quantumInformation", "s03_spacetimeThermodynamics"],
    "dynamics_traps_control": ["s03_spacetimeThermodynamics", "s05_biologyHomeostasis", "s07_formationCorruption"],
    "linear_substructural_logic": ["s01_logicEpistemics", "s08_economicsAllocative", "s10_lawEthicsJustice"],
    "modal_ontology_logic": ["s01_logicEpistemics", "s12_theologyFinality"],
    "quantum_contextuality": ["s02_quantumInformation", "s06_mindAgency"],
    "complexity_ai_alignment": ["s01_logicEpistemics", "s06_mindAgency", "s09_institutionsGovernance"],
    "causal_sets_posets": ["s03_spacetimeThermodynamics", "s04_cosmologyMacro"],
    "graph_combinatorics_matching": ["s01_logicEpistemics", "s08_economicsAllocative", "s11_historyPhilology"],
    "optimization_control": ["s08_economicsAllocative", "s05_biologyHomeostasis"],
    "geometry_physics_spacetime": ["s03_spacetimeThermodynamics", "s04_cosmologyMacro"],
}


def clean_text(s: str, limit: int = 360) -> str:
    s = re.sub(r"\s+", " ", s).strip()
    if len(s) > limit:
        s = s[:limit].rstrip() + "..."
    return s


def classify(haystack: str) -> tuple[str, str]:
    topics: list[str] = []
    strata_set: set[str] = set()
    for name, pat in TOPIC_RULES:
        if pat.search(haystack):
            topics.append(name)
            for st in TOPIC_TO_STRATA.get(name, []):
                strata_set.add(st)
    if not topics:
        topics = ["pure_math_general"]
        strata_set.add("s01_logicEpistemics")
    return ",".join(topics), ",".join(sorted(strata_set))


def inspect_lean_file(path: Path, max_bytes: int = 8192) -> tuple[str, str, str, int, int, int]:
    """Fast O(n) header scanner returning (heading_title, doc_summary, decls_csv, line_count, has_sorry, has_megatheorem)."""
    try:
        with path.open("rb") as fh:
            head_raw = fh.read(max_bytes)
            rest_raw = fh.read(65536) if len(head_raw) == max_bytes else b""
    except OSError:
        return ("", "", "", 0, 0, 0)
    line_count = head_raw.count(b"\n") + rest_raw.count(b"\n") + 1
    head_text = head_raw.decode("utf-8", errors="ignore")

    doc_summary = ""
    heading_title = ""
    i_doc = head_text.find("/-!")
    if i_doc < 0:
        i_doc = head_text.find("/--")
    if i_doc >= 0:
        j_doc = head_text.find("-/", i_doc + 3)
        if j_doc > i_doc:
            block = head_text[i_doc + 3 : j_doc]
            m_h = HEADING_RE.search(block)
            if m_h:
                heading_title = clean_text(m_h.group(1), 160)
            doc_summary = clean_text(block, 300)

    decls: list[str] = []
    for m in DECL_RE.finditer(head_text):
        d = m.group(1)
        if d not in decls:
            decls.append(d)
        if len(decls) >= 10:
            break

    # Fast conservative byte check first (avoids regex unless token is present)
    has_mega = 1 if (b"megatheorem" in head_raw or b"megatheorem" in rest_raw) else 0
    has_sorry = 0
    if b"sorry" in head_raw or b"sorry" in rest_raw:
        scan_text = head_text + (rest_raw.decode("utf-8", errors="ignore") if rest_raw else "")
        for ln in scan_text.splitlines():
            s = ln.lstrip()
            if s.startswith("--") or s.startswith("/-"):
                continue
            code = s.split("--", 1)[0]
            if SORRY_RE.search(code):
                has_sorry = 1
                break
    return (heading_title, doc_summary, " ".join(decls), line_count, has_sorry, has_mega)


def load_oma_metadata() -> tuple[dict[str, dict[str, Any]], dict[str, int], dict[str, str]]:
    """Load catalog/extra/utility/open_review metadata for open-math-agents."""
    meta_by_id: dict[str, dict[str, Any]] = {}
    cat_path = OMA_ROOT / "data" / "catalog.json"
    if cat_path.exists():
        cat = json.loads(cat_path.read_text(encoding="utf-8"))
        for p in cat.get("problems", []):
            meta_by_id[p["id"]] = p

    extra_path = OMA_ROOT / "data" / "extra.json"
    if extra_path.exists():
        ex = json.loads(extra_path.read_text(encoding="utf-8"))
        for p in ex.get("problems", []):
            meta_by_id.setdefault(p["id"], p)

    extra2_path = OMA_ROOT / "data" / "extra2.json"
    if extra2_path.exists():
        ex2 = json.loads(extra2_path.read_text(encoding="utf-8"))
        for row in ex2.get("rows", []):
            if isinstance(row, list) and len(row) >= 2:
                pid = str(row[0])
                meta_by_id.setdefault(pid, {"id": pid, "title": str(row[1]), "fields": [str(row[2])] if len(row) > 2 else []})

    utility: dict[str, int] = {}
    util_path = OMA_ROOT / "data" / "utility.json"
    if util_path.exists():
        raw_u = json.loads(util_path.read_text(encoding="utf-8"))
        if isinstance(raw_u, dict):
            for k, v in raw_u.items():
                if isinstance(v, (int, float)):
                    utility[k] = int(v)

    review: dict[str, str] = {}
    rev_path = OMA_ROOT / "content" / "open_review.json"
    if rev_path.exists():
        rev = json.loads(rev_path.read_text(encoding="utf-8"))
        for status in ("confirmed", "known", "flagged"):
            bucket = rev.get(status, {})
            if isinstance(bucket, dict):
                for pid in bucket.keys():
                    review[pid] = status

    return meta_by_id, utility, review


def process_formal_papers(files: list[Path]) -> list[tuple]:
    rows = []
    base = FORMAL_PAPERS_ROOT.parent
    for p in files:
        rel = str(p.relative_to(base)).replace("\\", "/")
        parts = p.relative_to(FORMAL_PAPERS_ROOT).parts
        area = parts[0] if len(parts) > 1 else "Root"
        subarea = parts[1] if len(parts) > 2 else ""
        mod_name = rel[:-5].replace("/", ".")
        heading, doc_sum, decls, lcnt, has_sorry, has_mega = inspect_lean_file(p)
        title = heading or p.stem
        topics, strata = classify(f"{area} {subarea} {mod_name} {title} {decls} {doc_sum}")
        is_pure = 1 if (has_sorry == 0 and has_mega == 0) else 0
        rows.append((
            "formal-papers",
            rel,
            str(p),
            mod_name,
            "v4.36.0",
            area,
            subarea,
            title,
            "paperlib",
            0,
            topics,
            strata,
            decls,
            doc_sum,
            lcnt,
            has_sorry,
            has_mega,
            is_pure,
        ))
    return rows


def process_pequalnp_core(files: list[Path]) -> list[tuple]:
    rows = []
    base = PEQUALNP_ROOT.parent
    for p in files:
        rel = str(p.relative_to(base)).replace("\\", "/")
        parts = p.relative_to(PEQUALNP_ROOT).parts
        area = parts[0] if len(parts) > 1 else "Root"
        subarea = parts[1] if len(parts) > 2 else ""
        mod_name = rel[:-5].replace("/", ".")
        heading, doc_sum, decls, lcnt, has_sorry, has_mega = inspect_lean_file(p)
        title = heading or p.stem
        topics, strata = classify(f"pequalnp {area} {subarea} {mod_name} {title} {decls} {doc_sum}")
        is_pure = 1 if (has_sorry == 0 and has_mega == 0) else 0
        rows.append((
            "pequalnp",
            rel,
            str(p),
            mod_name,
            "v4.36.0",
            area,
            subarea,
            title,
            "core_checked",
            0,
            topics,
            strata,
            decls,
            doc_sum,
            lcnt,
            has_sorry,
            has_mega,
            is_pure,
        ))
    return rows


def process_pequalnp_outside_fast(files: list[Path]) -> list[tuple]:
    """Fast header-only indexing for the 141k single-gap files under Outside/."""
    rows = []
    base = PEQUALNP_ROOT.parent
    for p in files:
        rel = str(p.relative_to(base)).replace("\\", "/")
        parts = p.relative_to(PEQUALNP_ROOT).parts
        area = "Outside"
        subarea = parts[1] if len(parts) > 2 else ""
        mod_name = rel[:-5].replace("/", ".")
        heading, doc_sum, decls, lcnt, has_sorry, has_mega = inspect_lean_file(p, max_bytes=4096)
        title = heading or p.stem
        topics, strata = classify(f"pequalnp {subarea} {p.stem} {decls} {doc_sum}")
        is_pure = 1 if (has_sorry == 0 and has_mega == 0) else 0
        rows.append((
            "pequalnp",
            rel,
            str(p),
            mod_name,
            "v4.36.0",
            area,
            subarea,
            title,
            "outside_gap",
            0,
            topics,
            strata,
            decls,
            doc_sum,
            lcnt,
            has_sorry,
            has_mega,
            is_pure,
        ))
    return rows


def process_oma_proofs(
    files: list[Path],
    meta_by_id: dict[str, dict[str, Any]],
    utility: dict[str, int],
    review: dict[str, str],
) -> list[tuple]:
    rows = []
    for p in files:
        rel = str(p.relative_to(OMA_ROOT)).replace("\\", "/")
        stem = p.stem
        # Strip reduction suffix (.R1.H2) to locate parent problem metadata
        base_id = re.sub(r"\.R\d+\.H\d+$", "", stem)
        meta = meta_by_id.get(stem) or meta_by_id.get(base_id) or {}
        heading, doc_sum, decls, lcnt, has_sorry, has_mega = inspect_lean_file(p, max_bytes=8192)
        title = clean_text(str(meta.get("title") or heading or stem), 180)
        fields = meta.get("fields") or []
        area = str(fields[0]) if fields else (str(meta.get("source") or "open-math"))
        subarea = str(meta.get("source") or ("reduction_step" if base_id != stem else "proof"))
        rev_status = review.get(stem) or review.get(base_id) or "merged"
        util_score = utility.get(stem, utility.get(base_id, 0))
        stmt_snip = clean_text(str(meta.get("statement") or ""), 200)
        combined_doc = clean_text(f"{stmt_snip} {doc_sum}".strip(), 340)
        topics, strata = classify(f"{area} {subarea} {stem} {title} {decls} {combined_doc}")
        is_pure = 1 if (has_sorry == 0 and has_mega == 0 and rev_status != "flagged") else 0
        rows.append((
            "open-math-agents",
            rel,
            str(p),
            stem,
            "formal-conjectures",
            area,
            subarea,
            title,
            rev_status,
            util_score,
            topics,
            strata,
            decls,
            combined_doc,
            lcnt,
            has_sorry,
            has_mega,
            is_pure,
        ))
    return rows


def chunked(seq: list[Path], n_chunks: int) -> list[list[Path]]:
    if not seq:
        return []
    size = max(1, (len(seq) + n_chunks - 1) // n_chunks)
    return [seq[i : i + size] for i in range(0, len(seq), size)]


def process_oma_chunk(args: tuple[list[Path], dict[str, dict[str, Any]], dict[str, int], dict[str, str]]) -> list[tuple]:
    return process_oma_proofs(*args)


def main() -> int:
    t0 = time.time()
    DB_DIR.mkdir(parents=True, exist_ok=True)
    if DB_PATH.exists():
        DB_PATH.unlink()

    print("Scanning file lists across all 3 Apache-2.0 repositories on E:...", flush=True)
    fp_files = sorted(FORMAL_PAPERS_ROOT.rglob("*.lean"))
    pnp_all = sorted(PEQUALNP_ROOT.rglob("*.lean"))
    pnp_core = [p for p in pnp_all if "Outside" not in p.relative_to(PEQUALNP_ROOT).parts]
    pnp_out = [p for p in pnp_all if "Outside" in p.relative_to(PEQUALNP_ROOT).parts]
    oma_files = sorted((OMA_ROOT / "proofs").rglob("*.lean"))
    print(
        f"Counts: formal-papers={len(fp_files)}, pequalnp_core={len(pnp_core)}, "
        f"pequalnp_outside={len(pnp_out)}, open-math-agents={len(oma_files)}",
        flush=True,
    )

    meta_by_id, utility, review = load_oma_metadata()
    print(
        f"Loaded OMA metadata: catalog={len(meta_by_id)}, utility={len(utility)}, review={len(review)}",
        flush=True,
    )

    conn = sqlite3.connect(str(DB_PATH))
    conn.execute("PRAGMA journal_mode=OFF;")
    conn.execute("PRAGMA synchronous=OFF;")
    conn.execute("PRAGMA temp_store=MEMORY;")
    conn.execute(
        """
        CREATE TABLE entries (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            source TEXT NOT NULL,
            rel_path TEXT NOT NULL,
            abs_path TEXT NOT NULL,
            module_name TEXT NOT NULL,
            lean_toolchain TEXT NOT NULL,
            area TEXT NOT NULL,
            subarea TEXT NOT NULL,
            title TEXT NOT NULL,
            review_status TEXT NOT NULL,
            utility_score INTEGER NOT NULL,
            topics TEXT NOT NULL,
            ddf_strata TEXT NOT NULL,
            decls TEXT NOT NULL,
            doc_summary TEXT NOT NULL,
            line_count INTEGER NOT NULL,
            has_sorry INTEGER NOT NULL,
            has_megatheorem INTEGER NOT NULL,
            is_pure_standard INTEGER NOT NULL
        );
        """
    )

    insert_sql = """
        INSERT INTO entries (
            source, rel_path, abs_path, module_name, lean_toolchain,
            area, subarea, title, review_status, utility_score,
            topics, ddf_strata, decls, doc_summary, line_count,
            has_sorry, has_megatheorem, is_pure_standard
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?);
    """

    workers = min(20, (os.cpu_count() or 8))
    print(f"Indexing with {workers} worker processes...", flush=True)

    with ProcessPoolExecutor(max_workers=workers) as ex:
        # 1. formal-papers PaperLib
        t1 = time.time()
        for b in ex.map(process_formal_papers, chunked(fp_files, workers * 4)):
            conn.executemany(insert_sql, b)
        conn.commit()
        print(f"Indexed formal-papers ({len(fp_files)}) in {time.time() - t1:.1f}s", flush=True)

        # 2. open-math-agents proofs
        t2 = time.time()
        oma_args = [(ch, meta_by_id, utility, review) for ch in chunked(oma_files, workers * 2)]
        for b in ex.map(process_oma_chunk, oma_args):
            conn.executemany(insert_sql, b)
        conn.commit()
        print(f"Indexed open-math-agents ({len(oma_files)}) in {time.time() - t2:.1f}s", flush=True)

        # 3. pequalnp core
        t3 = time.time()
        for b in ex.map(process_pequalnp_core, chunked(pnp_core, workers * 2)):
            conn.executemany(insert_sql, b)
        conn.commit()
        print(f"Indexed pequalnp core ({len(pnp_core)}) in {time.time() - t3:.1f}s", flush=True)

        # 4. pequalnp Outside
        t4 = time.time()
        for b in ex.map(process_pequalnp_outside_fast, chunked(pnp_out, workers * 8)):
            conn.executemany(insert_sql, b)
        conn.commit()
        print(f"Indexed pequalnp outside ({len(pnp_out)}) in {time.time() - t4:.1f}s", flush=True)

    print("Building SQLite indexes and FTS5 full-text table...", flush=True)
    t5 = time.time()
    conn.execute("CREATE INDEX idx_entries_source ON entries(source);")
    conn.execute("CREATE INDEX idx_entries_area ON entries(area);")
    conn.execute("CREATE INDEX idx_entries_pure ON entries(is_pure_standard);")
    conn.execute("CREATE INDEX idx_entries_review ON entries(review_status);")
    conn.execute("CREATE INDEX idx_entries_util ON entries(utility_score DESC);")
    conn.execute(
        """
        CREATE VIRTUAL TABLE entries_fts USING fts5(
            module_name, area, subarea, title, topics, ddf_strata, decls, doc_summary,
            content='entries',
            content_rowid='id'
        );
        """
    )
    conn.execute(
        """
        INSERT INTO entries_fts(rowid, module_name, area, subarea, title, topics, ddf_strata, decls, doc_summary)
        SELECT id, module_name, area, subarea, title, topics, ddf_strata, decls, doc_summary FROM entries;
        """
    )
    conn.commit()
    print(f"Built FTS5 index in {time.time() - t5:.1f}s", flush=True)

    # Export summary statistics
    cur = conn.cursor()
    summary: dict[str, Any] = {
        "total_entries": cur.execute("SELECT COUNT(*) FROM entries").fetchone()[0],
        "pure_standard_entries": cur.execute("SELECT COUNT(*) FROM entries WHERE is_pure_standard = 1").fetchone()[0],
        "by_source": cur.execute(
            """
            SELECT source, COUNT(*), SUM(is_pure_standard), SUM(has_sorry), SUM(has_megatheorem)
            FROM entries GROUP BY source ORDER BY COUNT(*) DESC
            """
        ).fetchall(),
        "formal_papers_areas": cur.execute(
            """
            SELECT area, COUNT(*), SUM(is_pure_standard), SUM(has_megatheorem)
            FROM entries WHERE source='formal-papers'
            GROUP BY area ORDER BY COUNT(*) DESC
            """
        ).fetchall(),
        "pequalnp_areas": cur.execute(
            """
            SELECT area, COUNT(*), SUM(is_pure_standard)
            FROM entries WHERE source='pequalnp'
            GROUP BY area ORDER BY COUNT(*) DESC
            """
        ).fetchall(),
        "oma_review_status": cur.execute(
            """
            SELECT review_status, COUNT(*), SUM(is_pure_standard)
            FROM entries WHERE source='open-math-agents'
            GROUP BY review_status ORDER BY COUNT(*) DESC
            """
        ).fetchall(),
        "oma_top_confirmed": cur.execute(
            """
            SELECT module_name, area, title, utility_score, topics, rel_path
            FROM entries
            WHERE source='open-math-agents' AND review_status='confirmed' AND is_pure_standard=1
            ORDER BY utility_score DESC, line_count DESC LIMIT 30
            """
        ).fetchall(),
        "oma_top_utility": cur.execute(
            """
            SELECT module_name, area, title, review_status, utility_score, topics, rel_path
            FROM entries
            WHERE source='open-math-agents' AND is_pure_standard=1 AND utility_score > 0
            ORDER BY utility_score DESC LIMIT 30
            """
        ).fetchall(),
        "by_topic": {},
        "by_stratum": {},
    }

    topic_counts: dict[str, list[int]] = {}
    stratum_counts: dict[str, list[int]] = {}
    for topics_csv, strata_csv, pure in cur.execute("SELECT topics, ddf_strata, is_pure_standard FROM entries"):
        for t in topics_csv.split(","):
            if t:
                slot = topic_counts.setdefault(t, [0, 0])
                slot[0] += 1
                slot[1] += pure
        for st in strata_csv.split(","):
            if st:
                slot = stratum_counts.setdefault(st, [0, 0])
                slot[0] += 1
                slot[1] += pure
    summary["by_topic"] = sorted(topic_counts.items(), key=lambda kv: kv[1][0], reverse=True)
    summary["by_stratum"] = sorted(stratum_counts.items(), key=lambda kv: kv[0])

    SUMMARY_PATH.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    conn.close()
    print(
        f"DONE in {time.time() - t0:.1f}s! DB={DB_PATH} ({DB_PATH.stat().st_size / 1e6:.1f} MB) "
        f"total={summary['total_entries']} pure={summary['pure_standard_entries']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
