# Rank Thresholds for Common Generators of Permutation-Invariant Tensors

[Preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean entry point](CommonGeneratorThresholds.lean)

For each word length and rank threshold we minimize the size of a common rational rank-one generating set. It must cover all admissible invariant inputs after extension to every field of characteristic zero. The paper identifies the sublevel span at fixed polynomial thresholds, compares the cost with ordinary ranks of augmented hypergraph tensors and gives an exact first transition for two legs. The upper cutoff in the first-transition theorem is sufficient, with no claim of sharpness. A separate construction gives one pure basis whose shortest covering prefix has length less than four times optimal at every threshold.

## Reproduction

The project uses Lean 4.35.0 and [mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The Lean sources of [Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors](https://github.com/ixixi/invariant-tensor-rank/tree/c514cbc690f52348b7eb5829a9b6792c8b4e13e4) are included at that fixed revision under [vendor/invariant-tensor-rank](vendor/invariant-tensor-rank). Its Lake dependency is local. Run the following commands from the repository root.

```sh
(cd vendor/invariant-tensor-rank && sha256sum -c ../SHA256SUMS)
lake build
lake env lean checks/Verify.lean
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

The [verification file](checks/Verify.lean) prints the types, bodies and axiom dependencies of the declarations in the namespace `CommonGeneratorThresholds`. Field quantifiers are taken in an arbitrary fixed universe. The construction of the rational hull uses all rational linear projections from the coefficient field. The finite formulas apply in each such universe.

## Reading the proofs

Each short name below has prefix `CommonGeneratorThresholds.` in Lean. The files are under [CommonGeneratorThresholds](CommonGeneratorThresholds). The matrix arguments use `Bool` as the two-element leg type. For the sublevel list and the graph comparisons the extra leg is the single index `none` of `Option`.

| Paper | Lean sources | Main declarations |
| --- | --- | --- |
| Definition 1.1 and Lemmas 2.1–2.2 | Slices, Hull, Consequences | `commonCost_eq_rank`, `cost_embedding`, `universalSpan`, `hull_le`, `least_hull`, `hull_intersection`, `of_lift`, `rational_word_mem`, `rational_block_mem`, `price_spec` |
| Lemma 3.1 | Width, Cutoff, Consequences | `width_mono`, `width_mul`, `width_rate`, `width_rank_rate`, `graph_bounds` |
| Lemma 3.2 | OneDigit | `oneDigit_restriction`, `oneDigit_padded`, `oneDigit_bounds` |
| Theorem 3.3 | Cutoff, Span, Hull | `eventually_ready`, `block_span_eq`, `polynomial_span_eq`, `polynomial_hull`, `polynomial_cost` |
| Section 4, upper bound | Transport, Star, Upper, Graphs | `slice_transport`, `star_ranks`, `simultaneous_map`, `word_price_upper`, `graph_realized`, `graph_of_group` |
| Section 4, lower bound | Private, Panel, Lower, Consequences | `private_complete`, `private_value`, `panel_injective`, `selection_injective`, `selected_joint`, `star_slices_lower`, `half_budget` |
| Theorem 1.2 | Compare, Graphs | `lower_group`, `polynomial_cost_bounds`, `phi_spec`, `polynomial_cost_rate`, `phi_zero` |
| Sections 5.1–5.2 | Matrix, Letters, Coordinates, Normal, Overlap, Transition, FirstSpace | `matrix_rank`, `card_extra`, `coord_injective`, `diagonal_rank`, `morph_rank`, `centered_eq`, `first_normal`, `first_space`, `first_hull` |
| Theorem 1.3 and equation (1) | Projection, FirstSpace, FirstPrice, Boundary, Jump | `separated_cover`, `first_lower`, `first_transition`, `firstWidth_eq`, `first_window`, `strict_jump`, `trivial_price`, `binary_recovery` |
| Corollary 6.1 and equation (5) | Rectangular, Jump | `rectangular_rank`, `rectangular_rate`, `omega_fixed`, `phi_two`, `phi_trivial`, `binary_exponent` |
| Equation (6) and its numerical application | Application | `RectangularInput`, `rectangular_substitution`, `binary_curve`, `binary_values`, `binary_saving` |
| Theorem 1.4 and Proposition 7.1 | Order, Relative, Compare | `initial_optimal`, `ordered_competitive`, `cutIndex_growth`, `competitive_words`, `competitive_blocks`, `simultaneous_rate` |

In Section 3.3 extraction uses a fixed content block, a frequent reference tuple and a support of feasible requests. The lower comparison in Section 4.2 uses the closed asymptotic rank bound directly, so its reference need not coincide with the one used in the sublevel basis.

The length hypotheses collected in `Ready` are proved eventually in `eventually_ready` using the fixed incidence expansion and extraction theorems. Both the alphabet sizes and the real exponent are fixed before that cutoff. The assertions about rates are expressed with an arbitrary positive error in the exponent.

## Scope of the numerical application

The only additional mathematical input in the numerical application is equation (6), the positive-arm calculation for dyadic formats from [Vassilevska Williams, Sections 4 and 4.1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf). The [application file](CommonGeneratorThresholds/Application.lean) states it as the premise `RectangularInput` and checks its specialization to two binary alphabets. The fixed-format identification, all cost comparisons, the exact recovery of finite matrix multiplication ranks and the basis bounds are independent of this premise. The finite ranks remain symbolic.
