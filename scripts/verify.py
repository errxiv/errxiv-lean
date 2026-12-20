#!/usr/bin/env python3
"""Verify integrity and hygiene of the errxiv-lean corpus."""

import csv
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_PATTERNS = re.compile(
    r"(CLAS-GPU|CLAS-OFFICE|scihub|libgen|Tailscale|C:\\Users|/home/scihub)",
    re.IGNORECASE,
)


def main() -> int:
    errors = []

    # 1. Count Lean files by category
    lean_root = ROOT / "lean"
    lean_counts = {}
    for cat_dir in sorted(p for p in lean_root.iterdir() if p.is_dir()):
        lean_counts[cat_dir.name] = sum(1 for _ in cat_dir.rglob("*.lean"))
    total_lean = sum(lean_counts.values())
    if total_lean == 0:
        errors.append("No .lean files found under lean/")

    # 2. Validate metadata/papers.jsonl and metadata/papers.csv
    papers_jsonl = ROOT / "metadata" / "papers.jsonl"
    paper_ids = set()
    with open(papers_jsonl, encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            try:
                obj = json.loads(line)
            except json.JSONDecodeError as e:
                errors.append(f"metadata/papers.jsonl:{i}: invalid JSON: {e}")
                continue
            pid = obj.get("id")
            if not pid:
                errors.append(f"metadata/papers.jsonl:{i}: missing id")
            paper_ids.add(pid)
            if "source" in obj or "provenance" in obj:
                errors.append(f"metadata/papers.jsonl:{i}: unsanitized internal field present")

    with open(ROOT / "metadata" / "papers.csv", encoding="utf-8") as f:
        csv_rows = list(csv.DictReader(f))
    if len(csv_rows) != len(paper_ids):
        errors.append(
            f"papers.csv row count ({len(csv_rows)}) != papers.jsonl unique ids ({len(paper_ids)})"
        )

    # 3. Validate all index JSONL files
    index_counts = {}
    for jf in sorted((ROOT / "index" / "jsonl").glob("*.jsonl")):
        n = 0
        with open(jf, encoding="utf-8") as f:
            for i, line in enumerate(f, 1):
                try:
                    json.loads(line)
                except json.JSONDecodeError as e:
                    errors.append(f"index/jsonl/{jf.name}:{i}: invalid JSON: {e}")
                n += 1
        index_counts[jf.name] = n

    # 4. Guard against accidental PDFs or sensitive strings
    for root, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d != ".git"]
        for fn in files:
            fp = Path(root) / fn
            if fp.suffix.lower() == ".pdf":
                errors.append(f"Forbidden PDF file: {fp.relative_to(ROOT)}")
                continue
            if fp == Path(__file__).resolve():
                continue
            if fp.suffix.lower() in {".lean", ".json", ".jsonl", ".csv", ".sql", ".md", ".txt"}:
                txt = fp.read_text(encoding="utf-8", errors="ignore")
                m = FORBIDDEN_PATTERNS.search(txt)
                if m:
                    errors.append(f"Forbidden pattern '{m.group(0)}' in {fp.relative_to(ROOT)}")

    print(f"Lean files ({total_lean} total): {lean_counts}")
    print(f"Metadata papers: {len(paper_ids)}")
    print(f"Index JSONL tables: {len(index_counts)} ({sum(index_counts.values())} total rows)")

    if errors:
        print(f"FAILED with {len(errors)} error(s):")
        for err in errors[:20]:
            print("  -", err)
        return 1

    print("OK: all integrity and hygiene checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
