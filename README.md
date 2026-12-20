# errxiv-lean

Machine-checked **Lean 4** formalization corpus and sanitized bibliographic metadata backing **[errXiv](https://github.com/errxiv)** — spanning **1,452 Lean 4 files (119,302 LOC)** and **1,000 papers** in compressed sensing & sparse recovery.

## Repository Layout

| Directory | Contents | Count / Size |
|---|---|---|
| `lean/atlas/` | Core theorem-atlas Lean 4 modules | 270 `.lean` files |
| `lean/recheck/` | Errata, explicit counterexample & re-verification Lean 4 modules | 6 `.lean` files |
| `lean/study/` | Alignment, anti-hallucination, concept & flagship evaluation modules | 645 `.lean` files |
| `lean/corpus/` | Corpus-scale extraction & generator Lean 4 modules | 296 `.lean` files |
| `lean/early/` | Early benchmark & incremental formalization modules | 235 `.lean` files |
| `metadata/` | Sanitized 1,000-paper bibliographic records (`papers.jsonl`, `papers.csv`), 17,269 in-corpus citation edges (`citations.jsonl`), and DOI checks (`doi-results.json`) | 1,000 papers |
| `index/` | Relational index (`jsonl/*.jsonl`, `schema.sql`, `examples.sql`, `tables.csv`) linking papers, theorem locations, Lean declarations, cards, and review records | 26 tables |
| `scripts/verify.py` | Standard-library integrity checker (JSONL validity, file counts, leak guard) | Python 3.10+ |

## Toolchain

- **Lean 4**: `leanprover/lean4:v4.19.0` (see [`lean-toolchain`](lean-toolchain)).
- Module-level build digests and axiom records are tracked in `index/jsonl/recheck_build.jsonl` and `index/jsonl/declarations.jsonl`.

## Scope & Data Hygiene

- **No copyrighted PDFs**: Original publisher PDFs are excluded. Each paper in `metadata/papers.jsonl` is identified by OpenAlex Work ID (`W...`), DOI, arXiv ID (when available), and the SHA-256 fingerprint + page count of the referenced PDF version.
- **Scope boundaries**:
  - `metadata/papers.jsonl` covers the **1,000-paper** compressed sensing bibliography (with 17,269 in-corpus citations).
  - `index/jsonl/` captures the structured theorem-atlas snapshot (**134** papers in cards, **212** cards, **55** shared sub-propositions, **68** equivalence groups, **57** flagged paper discrepancies across 46 papers, and **32** model counterexamples).
  - Flagged discrepancies apply strictly to the specific reading, location, and stated hypotheses recorded in `index/jsonl/reviews.jsonl` and should not be extrapolated into paper-wide or field-wide error rates.

## Quick Verification

```bash
python scripts/verify.py
```

## Loading Metadata (Python)

```python
import json

with open("metadata/papers.jsonl", encoding="utf-8") as f:
    papers = [json.loads(line) for line in f]

print(f"Loaded {len(papers)} papers; in_atlas = {sum(p['in_atlas'] for p in papers)}")
```

## License

- Lean 4 source files and scripts: **MIT License** (see [`LICENSE`](LICENSE)).
- Structured bibliographic metadata and index tables: **CC-BY-4.0** (bibliographic records derived from OpenAlex / Crossref / arXiv).
