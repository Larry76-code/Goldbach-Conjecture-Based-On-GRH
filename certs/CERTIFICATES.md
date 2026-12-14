# Certificate inventory

Every numerical constant quoted in the paper is backed by one of the JSON files below.
Run `python3 scripts/verify_certs.py` to re-check all of them.

| File | What it certifies | Paper location |
|---|---|---|
| `e3_core.json` | E3 anchor table: diag_P = D_N + K_N + T_N at N = 210, 2310, 30030, 510510 (s₀ = 0.6 + 5i) | §7, App. C |
| `ANCHOR_BASE.json` | independent recomputation of the E3 anchors (mpmath dps = 50) + the C′ scalars + rulings on `trK` / `lambda_max` | §7, App. C |
| `ANCHOR_arb_S_N.json` | Arb intervals for S_N(T) (T = 20, 40, 60) at N = 30030, 510510, and 4·asinh(40) | §6.5 (C′ = C₁·S_N(T)) |
| `ANCHOR_arb_Cprime_bounds.json` | lower/upper bounds for C′ = C₁·S_N(T) | §6.5 |
| `Cprime_S.json` | C′ = C₁·S_N(T) with self-adjoint and Riesz–Thorin fallback variants; F_E4 = (9/8)² + 40² = 1601.265625 | §6.5 |
| `Cprime_constants.json` | auxiliary constants in the C′ chain | §6.5 |
| `geometric_series.json` | geometric-series constant used in the finite synthesis (E6) | §5.6 |
| `rayleigh_example.json` | Rayleigh-quotient numerical sanity check (E4) | §5.4 |
| `schur_const.json` | Schur-test constant in the E4 evaluation | §5.4 |
| `E3_anchor.json` | E3 anchor identity at N = 210 in exact rational form | §5.3 |
| `ladder_eta30030.json` | ladder anchors: η at N = 30030 (two equivalent expressions), h > 0, η < 1/4 | §4 |
| `Paired_shape_cert.json`, `Paired_constants_cert.json`, `Paired_rig_interval.json` | paired explicit formula: window-shape constant, explicit constants, rigidity interval | §6.1–6.2 |
| `WeilFamily_certs.json` | Guinand–Weil family-identity numerics (D_d, K_d, B̃_χ, P0_χ, gauge X_χ) | §6.3 |
| `PSD_F2.json` | trace (trK, `d = 105`) and `max_qnorm2` intervals for the probe operator | §5.7, App. C |
| `PSD_lemmaD_105.json`, `PSD_lemmaD_1155.json`, `PSD_lemmaD_targets.json` | Lemma D target comparisons (PSD tail operator) | §5.7 |
| `PSD_epsilonM.json`, `PSD_epsilonM_bernstein.json` | ε_M constants and the Bernstein factor ρ^(−200)/(ρ−1) | §5.7 |
| `bernstein_*.json` | Bernstein factors at ρ = 105, 1155 and the exact anchor 2^(−200) | §5.7 |
| `block_identity_probe.json` | numerical probe for the block identity P = D̃ − M̃ | §5.8 |
| `ratio_newton.json` | Newton–Girard ratio probe | §5.9 |

| W1_H0.json | explicit constants c_phi, C_Q, H0, c of Appendix E (256-bit Arb intervals); W1_H0_recheck512.json records an independent 512-bit recomputation | App. E |

## Errata / source of record

* The quantity `diag_P` at N = 30030 is **17.055281225454**, not 8.304 (8.304 is the
  N = 210 value).  The table in `e3_core.json` is the source of record.
* `trK = 18476.6187306777` is the trace of the **probe operator at d = 105**
  (not N = 210); its strict interval is in `PSD_F2.json`.
* The value `lambda_max = 0.3516` appears only in an exploratory computation not included in this repository and has
  **no certificate**; it is deliberately **not used** anywhere in the paper or in the
  verification.  The certified replacement anchor is `max_qnorm2` in `PSD_F2.json`.
* Anchor tables are displayed to 12 decimal digits (rounded); residuals of order
  1e-12 are display rounding, not identity failure.
