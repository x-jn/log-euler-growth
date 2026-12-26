# Local verification for the smooth growth paper

The checks below used the sources in this snapshot on 26 December 2026 UTC.
Lean is pinned to v4.37.1 and the Mathlib revision is
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. There are 37 applications covering all 35 targets.
The standalone Challenge imports only Mathlib modules. The development and the
specification were built separately. All 35 compared results have the
axiom set `propext`, `Classical.choice`, `Quot.sound`.

| Command or check | Exit | Evidence |
| --- | --- | --- |
| `lake --no-build build +Mathlib:olean` | 0 | Locked local cache available |
| `lake build` | 0 | 7,157 jobs including the library and Solution |
| `lake build Challenge` | 0 | 5,691 jobs, 35 expected specification placeholders |
| `lake env lean -j1 Acceptance.lean` | 0 | [Applications](Acceptance.lean) and [axioms](verification/axioms.txt) |
| `scripts/compare private/work/replay --local-exports-on-macos` | 0 | [Comparator report](verification/comparison-result.json) |
| `lake check --paranoid --from-export private/work/replay/solution.ndjson --json` | 2 | macOS lacks Linux namespaces for bubblewrap |
| Same export check with `--inadvisably-no-sandbox` | 0 | [Six successful kernel reports](verification/kernel-replay.json) |
| `scripts/paper` | 0 | Three passes per build, 63 pages, identical PDFs from the sources and the extracted ZIP |

The macOS checks used trusted, locally produced exports. These runs verified
statement comparison, axiom usage and kernel acceptance of the exports.
They did not test a sandboxed build. In the reports a skipped build or
export indicates that the corresponding input was supplied from the
preceding step. Use a clean Linux checkout for independent sandboxed
comparison. A successful comparison does not certify the interpretation
of definitions or the analytic extensions in the paper.

## SHA-256 of local artifacts

| File | Digest |
| --- | --- |
| Solution export | `4b3bbf1e36cab862fee54e482e262f5cdfd8ff9cd909f2091f3d763eb9d5d71d` |
| Challenge export | `6ebe386204a7fd73940463fc6fd0721b98f7499f00eee298f6aabf946bb8d2f1` |
| [PDF](output/pdf/log-euler-growth.pdf) | `858c0604120ebc10076801fa014f4810c706e3044ee755d20cb3f732513a5097` |
| [Archive](output/log-euler-growth-tex.zip) | `35df16cf8568840bccde9b238c9263f24f193e6a148f1302481da144f7991ec6` |

TeX releases on other installations may produce different PDF bytes.
The export files can be regenerated with `scripts/compare`. They are
excluded from the repository.
