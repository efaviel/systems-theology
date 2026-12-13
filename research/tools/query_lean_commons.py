#!/usr/bin/env python3
"""Query the unified SQLite + FTS5 index across all 3 Apache-2.0 external Lean 4
repositories on E: (formal-papers/PaperLib, pequalnp-proofs, open-math-agents).

Examples:
  python tools/query_lean_commons.py "clopper pearson"
  python tools/query_lean_commons.py --topic dp_privacy_crypto --pure-only --limit 25
  python tools/query_lean_commons.py --source open-math-agents --confirmed-only --limit 25
  python tools/query_lean_commons.py --stratum s09_institutionsGovernance --limit 25
  python tools/query_lean_commons.py --stats
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sqlite3
import sys

DEFAULT_DB = Path(r"E:\lean-commons-index\commons.db")
DEFAULT_SUMMARY = Path(r"E:\lean-commons-index\summary.json")


def main() -> int:
    ap = argparse.ArgumentParser(description="Search the unified Apache-2.0 Lean 4 Commons index.")
    ap.add_argument("query", nargs="?", default="", help="FTS5 full-text query (optional)")
    ap.add_argument("--db", type=Path, default=DEFAULT_DB, help="Path to commons.db")
    ap.add_argument("--source", choices=["formal-papers", "pequalnp", "open-math-agents"], default=None)
    ap.add_argument("--area", default=None, help="Filter by exact area name")
    ap.add_argument("--topic", default=None, help="Filter by DDF topic tag")
    ap.add_argument("--stratum", default=None, help="Filter by DDF reality stratum tag")
    ap.add_argument("--pure-only", action="store_true", help="Only zero-sorry, zero-megatheorem, non-flagged files")
    ap.add_argument("--confirmed-only", action="store_true", help="Only review_status = confirmed")
    ap.add_argument("--no-outside", action="store_true", help="Exclude pequalnp Outside/ single-gap files")
    ap.add_argument("--min-utility", type=int, default=0, help="Minimum utility score (open-math-agents)")
    ap.add_argument("--limit", type=int, default=25, help="Max results")
    ap.add_argument("--stats", action="store_true", help="Print aggregate index statistics")
    ap.add_argument("--json", action="store_true", help="Emit JSON results")
    args = ap.parse_args()

    if args.stats:
        if not DEFAULT_SUMMARY.exists():
            print(f"Summary not found at {DEFAULT_SUMMARY}. Run tools/build_lean_commons_index.py first.", file=sys.stderr)
            return 1
        data = json.loads(DEFAULT_SUMMARY.read_text(encoding="utf-8"))
        if args.json:
            print(json.dumps(data, indent=2))
            return 0
        print(f"Total indexed Apache-2.0 Lean 4 files: {data['total_entries']:,} (pure standard: {data['pure_standard_entries']:,})")
        print("\nBy source (source, total, pure, sorry, megatheorem):")
        for row in data["by_source"]:
            print(f"  {row[0]:18s} total={row[1]:7,}  pure={row[2]:7,}  sorry={row[3]:5,}  mega={row[4]:5,}")
        print("\nBy DDF topic (topic, total, pure):")
        for topic, (tot, pur) in data["by_topic"]:
            print(f"  {topic:30s} total={tot:7,}  pure={pur:7,}")
        print("\nBy DDF Reality Stratum (stratum, total, pure):")
        for st, (tot, pur) in data["by_stratum"]:
            print(f"  {st:30s} total={tot:7,}  pure={pur:7,}")
        return 0

    if not args.db.exists():
        print(f"Database not found at {args.db}. Run tools/build_lean_commons_index.py first.", file=sys.stderr)
        return 1

    conn = sqlite3.connect(str(args.db))
    where: list[str] = []
    params: list[object] = []

    if args.source:
        where.append("e.source = ?")
        params.append(args.source)
    if args.area:
        where.append("e.area = ?")
        params.append(args.area)
    if args.topic:
        where.append("(',' || e.topics || ',') LIKE ?")
        params.append(f"%,{args.topic},%")
    if args.stratum:
        where.append("(',' || e.ddf_strata || ',') LIKE ?")
        params.append(f"%,{args.stratum},%")
    if args.pure_only:
        where.append("e.is_pure_standard = 1")
    if args.confirmed_only:
        where.append("e.review_status = 'confirmed'")
    if args.no_outside:
        where.append("NOT (e.source = 'pequalnp' AND e.area = 'Outside')")
    if args.min_utility > 0:
        where.append("e.utility_score >= ?")
        params.append(args.min_utility)

    where_sql = (" AND ".join(where)) if where else "1=1"
    if args.query.strip():
        sql = f"""
            SELECT e.source, e.module_name, e.area, e.subarea, e.title, e.review_status,
                   e.utility_score, e.is_pure_standard, e.topics, e.decls, e.abs_path, e.doc_summary
            FROM entries_fts f
            JOIN entries e ON e.id = f.rowid
            WHERE entries_fts MATCH ? AND {where_sql}
            ORDER BY bm25(entries_fts), e.is_pure_standard DESC, e.utility_score DESC
            LIMIT ?
        """
        params = [args.query.strip()] + params + [args.limit]
    else:
        sql = f"""
            SELECT e.source, e.module_name, e.area, e.subarea, e.title, e.review_status,
                   e.utility_score, e.is_pure_standard, e.topics, e.decls, e.abs_path, e.doc_summary
            FROM entries e
            WHERE {where_sql}
            ORDER BY e.utility_score DESC, e.is_pure_standard DESC, e.line_count DESC
            LIMIT ?
        """
        params = params + [args.limit]

    rows = conn.execute(sql, params).fetchall()
    conn.close()

    if args.json:
        keys = [
            "source", "module_name", "area", "subarea", "title", "review_status",
            "utility_score", "is_pure_standard", "topics", "decls", "abs_path", "doc_summary",
        ]
        print(json.dumps([dict(zip(keys, r)) for r in rows], indent=2))
        return 0

    print(f"Found {len(rows)} result(s):")
    for i, r in enumerate(rows, 1):
        src, mod, area, sub, title, rev, util, pure, topics, decls, abs_p, doc = r
        pure_tag = "PURE" if pure else "NONPURE"
        util_tag = f" util={util}" if util else ""
        print(f"{i:2d}. [{src} | {area}/{sub} | {rev} | {pure_tag}{util_tag}] {mod}")
        print(f"    Title:  {title}")
        print(f"    Topics: {topics}")
        if decls:
            print(f"    Decls:  {decls[:160]}")
        print(f"    Path:   {abs_p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
