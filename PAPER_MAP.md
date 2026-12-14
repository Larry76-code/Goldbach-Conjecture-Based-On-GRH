# PAPER_MAP — paper ↔ Lean declarations

Companion to `paper/main.pdf` (revised version).  Columns: **paper item** — where it appears;
**Lean declaration** — the machine-checked counterpart; **kind** — `proved` (full proof in Lean),
`statement` (statement formalized, proof not), or `cited` (analytic input from the literature,
not formalized).

## §4 — The ladder B`_1 `(A) ⇒ S (Theorem A)

| Paper item | Lean declaration | kind |
|---|---|---|
| Lem 4.1 η-substitution | `GHProof.Ladder.eta_identity` | proved |
| Lem 4.2 h > 0 | `GHProof.Ladder.h_pos` | proved |
| Lem 4.3 1/√(1−η) ≥ 1 (η<1 and η≤1/4) | `one_le_inv_sqrt`, `one_le_inv_sqrt_of_le_fourth` | proved |
| Lem 4.4 threshold substitution | `ladder_substitution` | proved |
| Lem 4.5 inequality chain | `ladder_ineq_chain` | proved |
| **Thm 4.6 (Theorem A: B`_1` ⇒ S)** | `ladder_core` | proved |
| Lem 4.7 η → 0 (main term) | `eta_tendsto_zero` | proved |
| effective threshold N`_S` ≤ 4·10¹⁸ | `EffectiveThresholdOK` | statement |
| Thm 1.1 / Prop 4.1 of the literature (Goldbach conditional) | — | cited |

## §5–§6 — definitions and the equivalence (Theorem C)

| Paper item | Lean declaration | kind |
|---|---|---|
| Def 5.2 R(A) (diagonal family-average) | `GHProof.Statement.RA` | statement |
| Def 5.2 Q1 (per-character) | `RAmax` | statement |
| Def 5.3 R`^sharp`, R`^flat` (point-value / grid) | — (defined only in the paper) | — |
| Prop 5.x Q1 ⇒ Q2 | `GHProof.CrossMap.RAmax_imp_RA` | proved |
| R(A) monotone in A | `RA_antitone` | proved |
| **Thm 6.12 (Theorem C) headline B`_1^{(T)}` ⟺ R`^sharp`, c = 0** | `RA_imp_B1_of_bridge`, `_shift`, `_c0`, `_map` (conditional on the E4 bridge) | proved (conditional) |
| unconditional R(A) ⇒ B`_1` | `ra_implies_b1_statement` | statement |
| open bridges (Remark 6.13): R`^flat`⇒R`^sharp`, B`_1^{(T)}`⇒B`_1` | — (explicitly open) | — |

## The six steps E1–E6

| Paper item | Lean declaration | kind |
|---|---|---|
| E1 odd-character projection | `GHProof.E1E6.odd_sum_char_inv_mul_char_eq`, `e1_odd_char_orthogonality`; `GHProof.WeilIdentity.odd_sum_char_inv_mul_char_eq` | proved |
| E2 partial fractions | `GHProof.E1E6.partfrac_prod_double_sum`; `GHProof.PairedExplicit.partfrac_prod_double_sum` | proved |
| E3 object identity T_N = P_N − D_N − K_N | `Tdef`, `Tdef_unfold`, `Tdef_add_D_K`, `e3_finite_iff` | proved |
| E3 anchor values (N = 210, 2310, 30030, 510510) | `GHProof.CrossMap.anchor_E3_*` | proved (numerals) |
| E4 Rayleigh/Gram core | `gram_posSemidef`, `gram_rayleigh_trace`, `gram_entrywise_abs_le`, `posSemidef_diag_le_l2_opNorm`, `posSemidef_diag_abs_le_l2_opNorm` | proved |
| E4 finite geometric synthesis | `GHProof.FiniteCore.offdiag_le_synthesis` | proved |
| E5 family identity Ẽ = W̄² + Var − T_N | `GHProof.CrossMap.pairMeanOdd_eq_Wbar_sq_add_Var` (conditional `|X_N⁻| = φ/2`), `pairMeanFull_eq` (unconditional), `weil_main_identity_*` | proved |
| E6 reverse synthesis (bridge form) | `GHProof.CrossMap.RA_imp_B1_of_bridge` | proved (conditional) |
| T_N two expansions | `tn_two_expansions_eq`, `tn_eq_sub_iff` | proved |

## §7 — the quantitative gap (Theorems D, E)

| Paper item | Lean declaration | kind |
|---|---|---|
| Thm 7.2 paired explicit identity (identity layer) | `GHProof.PairedExplicit.partfrac_prod_double_sum`, `paired_decomp`, `paired_window_sum_diff` | proved |
| Thm 7.3 uniform error c = 3 (uniform-error layer) | `paired_cross_bound`, `paired_cross_bound_norm` | proved |
| Thm 7.5 GW expansion | `GHProof.WeilIdentity.weilIdentity`, `familyPairSum_of_gw` (finite model) | proved (finite model) |
| Thm 7.6 rate layer (Λ = 4 + 2A) | — | cited / open (analytic) |
| Prop 7.7 Lemma D | `GHProof.PositiveSublemmas.tailRankOne_posSemidef`, `tailRankOne_trace_eq`, `tailRankOne_dotProduct_ge` | proved |
| compression / 81→24 / Newton / HS | `GHProof.Compression.*`, `GHProof.CycleClasses.*`, `GHProof.Newton.*` | proved (see modules) |
| string theorem (Thm 7.x, quoted) | — | cited |

## §8 — machine verification (Theorem F)

The companion library GHProof (this repository): 16 modules + root, 16/16 modules compile,
184 #print axioms reports all within propext / Classical.choice / Quot.sound,
0 sorryAx, 30 certificates with 201 verification checks. See BUILD.md.

## Appendix E — the fixed-h relative bound W1

| Paper item | Lean declaration | kind |
|---|---|---|
| Def E.1 W1 | GHProof.W1Spec.W1 | definition |
| Def E.2 W2 | GHProof.W1Spec.W2 | definition |
| Thm E.3 sufficiency G >= (1-1/(2 sqrt 3)) c S | GHProof.W1Sufficiency.w1_sufficiency_sharp | proved |
| weaker constant 2/3 | GHProof.W1Sufficiency.w1_sufficiency | proved |
| fixed-h dictionary | GHProof.W1Sufficiency.w1_ofZeroFreeWidth | proved |
| W2 => G > 0 | GHProof.W1Spec.spec_implication_W2_to_pos | proved |

## Complete list of statement-only declarations

`EffectiveThresholdOK` (Ladder); `RA`, `RAmax`, `B1` and the `*Statement` hooks
(Statement); `ZeroPairRigidity`, `TnNormBound`, `E6Sufficiency` (E1E6);
`t1_algebraic_identity`, `psd_gram_identity`, `cabs_chain`, `diag_bound`,
`diag_relative_form`, `weighted_geometric_telescoping`, `sum_weighted_geometric_le`
(FiniteCore); the five `*Statement` hooks (BlockIdentity); six `*Stmt` lemmas (Newton);
`frobenius_submatrix_sq_le_stmt`, `schattenNormEnd`, `compression`,
`compressionSchattenLe` (Compression); `P1aTypeBound` (PositiveSublemmas);
`ra_implies_b1_statement`, `ra_implies_b1_shifted_statement` (CrossMap).

**Not formalized at all:** the point-value/grid rigidity definitions R`^sharp`/R`^flat`
(paper-only), the two open bridges of Remark 6.13, the analytic rate layer, and the
analytic inputs quoted from the literature.
