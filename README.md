# Integer and Fractional Rank Thresholds for Common Generators of Permutation-Invariant Tensors

[Preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean entry point](CommonGeneratorThresholds.lean)

For matrices indexed by binary words, the cost of spanning all low-rank invariant inputs has a growth exponent that stays constant between successive integers. Add a third index of binary words and the first fractional jump occurs at **$9/2$**.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. None requires an unproved external theorem. The final results in `Verified` use [proofs of the spectral and representation-theoretic inputs](#mathematical-inputs-and-their-proofs). The [transitive axiom dependencies](checks/Verify.lean) are limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Let $M_N(u)$ be the fewest rational pure tensors whose span, after scalar extension to any characteristic-zero field, contains every invariant tensor of asymptotic rank at most $u$. Invariance means that a simultaneous permutation of the $N$ positions in all the words leaves each entry unchanged. Fix the alphabets and $s\ge0$, and let $N$ tend to infinity. The exponent in $M_N(N^s)=N^{\Phi(s)+o(1)}$ for three binary alphabets satisfies

$$
\Phi(s)=
\begin{cases}
6 & 4\le s<9/2,\\
49/8 & 9/2\le s<5.
\end{cases}
$$

**How frequent are the jumps?** Call an alphabet active if it has at least two letters. With at least three active alphabets, each sufficiently late interval $(n,n+1)$ contains $\Omega(\sqrt n)$ jumps. With exactly three, write $m\le q\le p$ for their sizes minus one. Theorem 11.1 gives a finite maximum for every $s$. The values and jump locations are rational. The initial plateau in $[n,n+1)$ has length $pq/n+O(n^{-3/2})$. For fixed $0<u<v<1$ and all large $n$, even $(n+u,n+v)$ contains $\Omega(n^{11/10})$ jumps, improving to $\Omega(n^{7/6})$ when $pq$ is a square. There are $O(n^{7/4})$ in $(n,n+1)$. The optimal exponent remains open.

**What does the cost measure at finite length?** For matrices it is the rational rank of a direct sum of multiplication tensors. For two binary alphabets and $N\ge9$,

$$
M_N(N-1)=M_N(N)=(N+1)^2+R_{\mathbb Q}\bigl(\mathrm{MM}(N-1,N-1,N-1)\bigr).
$$

Subtracting $(N+1)^2$ recovers the ordinary rational rank of square matrix multiplication of size $N-1$. This identity leaves the finite rank unevaluated. With at least two active alphabets the cost exponent at each nonnegative integer $s$ reduces to a single rectangular matrix multiplication exponent. With exactly two it is constant between integers.

For general fixed alphabets the paper compares the cost with ordinary ranks of augmented hypergraph tensors. For all sufficiently large $N$, finitely many hypergraph exponent inequalities characterize a basis of the sublevel span, including at equality. Evaluating these inequalities can itself be hard. For more than two legs of alphabet sizes $d_i$, the range $N\ge\max(9,2+\max_i d_i)$ and $1\le u<N(N-3)/2$ admits a basis criterion involving one unevaluated cubic asymptotic rank. In both the full-word and prescribed-content settings a single ordered pure basis achieves a factor strictly below four at every threshold.

## Palomar comparison

The [paper revision](https://github.com/ixixi/common-generator-thresholds/tree/c1be71cdf32ba4a67ef93e515c6dddb7a4ebfb3a) contains the original Lean development. This comparison keeps the paper and its source unchanged. The [Challenge](PalomarCGT/Challenge.lean) imports seven mathlib modules. The [Solution](PalomarCGT/Solution.lean) connects the five statements in [comparator.json](comparator.json) to the proofs in this repository. The [formalization record](formalization.yaml) describes their sources, assumptions, authorship and review.

| Declaration in `PalomarCGT` | Result | Main Lean input under `CommonGeneratorThresholds` |
| --- | --- | --- |
| `binary_matrices` | Equation (2) for two binary alphabets, including the endpoint $N=9$. | [`Verified.sharp_binary_recovery`](CommonGeneratorThresholds/VerifiedMatrix.lean) |
| `two_active` | Theorem 1.3 with exactly two active alphabets. Rounding down preserves the exponent. | [`phase_two`](CommonGeneratorThresholds/Phase.lean) |
| `three_binary` | Theorem 1.4 and Proposition 10.1 with three binary active alphabets. The first six plateaux, the first fractional jump, and a jump in every $(n,n+1/2]$ for integers $n$ from four onwards. | [`Verified.phase_binary` and `Verified.early_table_cells`](CommonGeneratorThresholds/VerifiedSpectrum.lean) |
| `many_jumps` | Theorem 1.4 with at least three active alphabets. For some $c>0$, every open interval $(n,n+1)$ contains at least $c\sqrt n$ jumps once the integer $n$ is sufficiently large. | [`Verified.phase_many`](CommonGeneratorThresholds/VerifiedSpectrum.lean) |
| `three_active` | Theorems 11.1–11.3 with three active alphabets. Finite maximum, rationality of values and jump locations, initial plateau length and jump count bounds. | [`Verified.three_thresholds` and `Verified.phase_count_upper`](CommonGeneratorThresholds/VerifiedThresholds.lean) |

All alphabets are finite and nonempty. The statement minimizes over a single rational generating set for all fields of characteristic zero in an arbitrary fixed universe. The proof identifies this minimum with the cost defined using rational projections. For multiplication the three index pairs are $(a,b)$, $(a,j)$ and $(b,j)$. For every growth statement [`polynomial_cost_rate`](CommonGeneratorThresholds/Compare.lean) supplies the exponent at each fixed $s$ with any positive error in the exponent. A jump means a positive gap above every earlier value on the nonnegative axis. Singleton alphabets do not count as active.

The comparison covers the five rows above. The sublevel basis, the general integer formula, the full matrix spectrum, the deficit estimates and the ordered-basis results remain in the accompanying development. Only the five theorem bodies in the Challenge have deliberate proof placeholders.

The original code is available under the [Apache License 2.0](LICENSE). The [paper](https://doi.org/10.5281/zenodo.25785499) and its LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean and its dependencies retain their own licenses. The selected sources of [OpenAI Math](vendor/OAI/LICENSE) and [TauCeti](vendor/TauCeti/LICENSE) retain Apache-2.0, and [FixedPointTheorems](vendor/FixedPointTheorems/LICENSE) retains MIT. The compatibility patch from OpenAI Math is credited in its [source notes](vendor/FixedPointTheorems/README.md). The module conversion affects OpenAI Math and FixedPointTheorems. Their source tables give both upstream and included hashes.

## Reproduction

The project uses Lean 4.35.0 and [mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The Lean sources of [Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors](https://github.com/ixixi/invariant-tensor-rank/tree/c514cbc690f52348b7eb5829a9b6792c8b4e13e4) are included at that fixed revision under [vendor/invariant-tensor-rank](vendor/invariant-tensor-rank). All mathematical dependencies beyond mathlib are included locally. The project also builds the selected modules of [OpenAI Math](vendor/OAI), [FixedPointTheorems](vendor/FixedPointTheorems) and [TauCeti](vendor/TauCeti) from source. Each directory records the upstream revision, license, local changes and per-file hashes.

Run these commands from the repository root. Allow time for the first build of the external libraries.

```sh
(cd vendor/invariant-tensor-rank && sha256sum -c ../SHA256SUMS)
lake build
lake env lean checks/Verify.lean
lake build PalomarCGT.Challenge PalomarCGT.Solution
lake comparator --config=comparator.json
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

The [verification file](checks/Verify.lean) prints the types, bodies and axiom dependencies of the named public declarations in the namespace `CommonGeneratorThresholds`. Field quantifiers are taken in an arbitrary fixed universe. The construction of the rational hull uses all rational linear projections from the coefficient field. The finite formulas apply in each such universe.

## Reading the proofs

Each short name below has prefix `CommonGeneratorThresholds.` in Lean. The table includes intermediate lemmas with explicit hypotheses. The last section of this guide gives the proofs of those inputs and the final entry points. The files are under [CommonGeneratorThresholds](CommonGeneratorThresholds). The matrix arguments use `Bool` as the two-element leg type. For the sublevel list and the graph comparisons the extra leg is the single index `none` of `Option`.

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
| Section 5, proof for sufficiently large lengths | Projection, FirstSpace, FirstPrice, Boundary, Jump | `separated_cover`, `first_lower`, `first_transition`, `firstWidth_eq`, `first_window`, `strict_jump`, `trivial_price`, `binary_recovery` |
| Theorems 1.5, 6.1 and 6.2 from general representation theory | YoungOperators, SchurSplit, SchurDual, SchurCoordinates, ClassicalLabels, PartitionFamily, MatrixClassical | `SchurWeyl`, `schur_multiplicity_extension`, `schur_dual_equivariant`, `schur_from_degrees`, `rational_coordinates`, `partition_price`, `rational_spectrum`, `finite_transition`, `rational_dimensions`, `rational_coefficient` |
| Theorem 6.1 | MatrixWindow, MatrixWindowHull, MatrixWindowJump, MatrixWindowSum | `SchurData`, `schur_project`, `schur_off_field`, `schur_copy_field`, `schur_minor`, `schur_hull`, `schur_price`, `schur_dimension`, `schur_growth`, `schur_growth_upper`, `schur_strict` |
| Theorem 1.5 and equation (2) | MatrixWindowDegree, MatrixWindowSharp, MatrixWindowOrder, MatrixWindowSum | `MatrixSpectrumInput`, `sharp_dimension`, `sharp_hull`, `sharp_transition`, `second_degree_third`, `sharp_window`, `sharp_power_order`, `sharp_binary_recovery` |
| Theorem 6.2 | MatrixBoundaryShape, MatrixBoundaryDegree, MatrixBoundaryThreshold, MatrixBoundaryWidth, MatrixBoundaryCost, MatrixBoundaryRate | `MatrixDimensionInput`, `young_factor`, `fixed_tail_iff`, `matrix_layer_profile`, `below_boundary`, `above_boundary`, `matrix_coefficient_rate` |
| Theorem 7.1 | MultiWindow through MultiWindowSpace, MultiWindowRaw | `Multi.simplex_degree`, `Multi.beta_bounds`, `Multi.binary_bit`, `Multi.pair_bit_rule`, `Multi.two_positions`, `Multi.pair_change`, `Multi.mixed_unique`, `Multi.simplex_normal`, `Multi.basis_rank`, `Multi.basis_independent`, `Multi.window_span`, `Multi.window_hull`, `Multi.window_hull_count`, `Multi.raw_independent`, `Multi.raw_hull` |
| Corollary 7.2 and Proposition 7.3 | MultiWindowBlock through MultiWindowBlockCount, MultiWindowFirstFinal | `Multi.block_ind`, `Multi.block_window_span`, `Multi.block_window_hull`, `Multi.block_dimension`, `Multi.pair_block_bound`, `Multi.first_block`, `Multi.first_word` |
| Proposition 7.4 | MultiWindowProject through MultiWindowGrowth | `Multi.multi_plateau`, `Multi.kernel_bound`, `Multi.multi_jump`, `Multi.added_independent`, `Multi.multi_growth` |
| Corollary 8.1 and equation (11) | Rectangular, Jump | `rectangular_rank`, `rectangular_rate`, `omega_fixed`, `phi_two`, `phi_trivial`, `binary_exponent` |
| Equation (12) and its application | Application | `RectangularInput`, `rectangular_substitution`, `binary_curve`, `binary_values`, `binary_saving` |
| Lemma 9.1 | FewLeaves, FullEdge | `few_leaves_price`, `full_edge_width`, `full_edge_compare`, `phi_full_edge`, `phi_full_edge_bounds` |
| Section 9.2, from general spectral results | RawPoint, RawProfiles, ZhouLaws, RawTriangle, RawSpectrum, RawWeights, RawPowers, RawLimit, RawLabels, RawApplication | `RawPoint`, `ZhouLaws`, `RawPoint.profile_incident`, `ZhouLaws.subset_profile`, `ZhouLaws.profile_cut`, `ZhouLaws.triangle_value`, `ZhouLaws.real_rank_limit`, `ZhouLaws.support_limit`, `zhou_spectral` |
| Theorem 1.3 and Proposition 9.2 | WeightedBridge, Lightest, Copositive, KruskalArithmetic, Kruskal, Phase | `SpectralInput`, `edge_tensor_tau`, `lightest_exists`, `product_cut_lower`, `lightest_cut`, `star_cut_bound`, `weighted_shared`, `phi_envelope`, `strict_saving`, `phase_integer`, `phase_two` |
| Theorem 1.4 and Propositions 10.1–10.3 | ThreeLeaves, ThreeSort, UnitStar, EarlyJump, BinaryThree, JumpArithmetic, JumpBudget, JumpCount, JumpRates, FractionalLower, SharpThree, Phase | `triple_tau`, `grouped_graph_lower`, `grouped_lower`, `phi_right_continuous`, `phi_jump_between`, `early_table_cells`, `phase_binary`, `gain_choice`, `unit_shift`, `phase_bounds`, `phase_many`, `phase_sharp` |
| Section 6.1, degree and multiplicity calculations | SpechtLabels | `degree_pair`, `weyl_row_label`, `weyl_pieri`, `low_degree_cases`, `specht_from_degrees` |
| Sections 8–9, numerical specialization | SpectralConsequences | `spectral_to_rectangular`, `spectral_binary` |
| Section 11.1, four vertices | FourMetric through FourMaximum, ThreeDominance, AssignmentPairs, BestAssignment | `four_maximum`, `triangle_transfer`, `sorted_three_upper`, `best_assignment_upper` |
| Theorems 11.1–11.3, combined statement | ThresholdLaw | `three_thresholds` |
| Theorem 11.1 and the jump rule | ThreeMass, ThreeLaw, ThreeExact, ThreeEvents, ThreeIntegration, EventTime | `three_mass_exists`, `assigned_lower`, `best_assignment`, `assignment_upper`, `three_law`, `candidates_card`, `phase_real`, `event_open`, `event_before`, `event_budget`, `ThreeLaw.independent`, `ThreeLaw.normalized_mono` |
| Theorem 11.2 and the two scales | ThreeTarget, ThreeGain, ThreeNear, TangentBoundary through TangentCrossing, RootScale | `gain_shift_mono`, `gain_shift_identity`, `root_budget`, `near_to_gain`, `tangent_crossing`, `phase_leading`, `phase_plateau`, `phase_deficit`, `phase_boundary`, `phase_linear` |
| Sections 11.2 and 11.4, strict margins and the actual rounding error in (22) | ShortMargin | `ShortBounds`, `margin_side`, `margin_loss`, `short_margin`, `near_margin`, `tangent_margin`, `frequent_margin` |
| Sections 11.3–11.4 | ThreeWinner, LocalCount, ThreeHeight, JumpWindow | `GainShift.second_bound`, `winner_local`, `ThreeLaw.localize`, `event_box_count`, `window_measure`, `ThreeLaw.window_lower`, `phase_count_upper` |
| Section 11.5 | SquareRotation through SquareFrequency | `square_period`, `square_affine_error`, `frequent_rotation`, `square_round`, `square_frequency` |
| Section 11.6 and Lemma 11.4 | ThreeBox, ThreeBoxRounding, ThreeBoxFacts, LocalPlane, PlaneRound, ThreeExceptional | `ThreeBox.translated_ball`, `ThreeBox.translated_cube`, `box_rounding`, `approx_square`, `plane_bounds`, `plane_round`, `exceptional_frequency`, `round_frequency` |
| Theorem 11.3 | IrrationalEvents, ThreeResults | `phase_model`, `irrational_frequency`, `phase_nonsquare`, `phase_square`, `phase_superlinear` |
| Theorem 1.6, Proposition 12.1, Corollary 12.2 | Order, Relative, Compare, MultiWindowFirstFinal | `initial_optimal`, `ordered_competitive`, `cutIndex_growth`, `competitive_words`, `competitive_blocks`, `simultaneous_rate`, `Multi.single_cutIndex`, `Multi.pair_cutIndex` |

In Section 3.3 extraction uses a fixed content block, a frequent reference tuple and a support of feasible requests. The lower comparison in Section 4.2 uses the closed asymptotic rank bound directly, so its reference need not coincide with the one used in the sublevel basis.

The length hypotheses collected in `Ready` are proved eventually in `eventually_ready` using the fixed incidence expansion and extraction theorems. Both the alphabet sizes and the real exponent are fixed before that cutoff. The assertions about rates are expressed with an arbitrary positive error in the exponent.

## Mathematical inputs and their proofs

The four entry points below have exactly the hypotheses on the parameters in the paper.

| Result | Entry point under `CommonGeneratorThresholds` |
| --- | --- |
| Three active alphabets, real thresholds, plateau length and jump counts | `Verified.three_thresholds` |
| Matrix cost and dimension at every threshold | `Verified.partition_price` |
| The coefficient in front of an integer power of the word length | `Verified.rational_coefficient` |
| A common optimal order below the second matrix transition and both strict increases | `Verified.finite_transition` |

For the spectral argument, `zhou_laws` supplies the seven statements in `ZhouLaws`, following the conventions of [Zhou, version 3](https://arxiv.org/pdf/2611.38525v3). The proof converts between rational arrays and the tensor classes of OpenAI Math. The modules RawGraph and RawCopositive prove the cut criterion and copositivity. For rational tensors, RawCopositive adapts the separation and polynomial multiplication arguments in [Sections 3–5 of Zhou’s earlier paper](https://arxiv.org/pdf/2610.34273v3). RawOrdered uses the identification of the support function with the rectangular exponent and its evaluation over the rationals. This covers a zero shortest edge. The positive-arm identity used in Section 8 appears separately in `Verified.rectangular_formula`. The integer maximizer, the rounding rule for two active alphabets and the step-function property are independent of the numerical evaluation.

For matrices, `tableau_degrees`, `tableau_schur_weyl` and `low_degrees tableau_degrees` supply `YoungDegrees`, `SchurWeyl` and `LowDegrees` for one family of degrees at all lengths. The proofs use TauCeti for standard tableaux, Specht modules and Weyl modules. The rational models, change of field, explicit partition labels and classification of degrees below the second transition are connected to the same matrix coordinates. See `Verified.layer_profile` for the coefficient test including equality and `Verified.partition_growth` for the bounds on the price difference. The common spectrum also supplies the multileg results in VerifiedMulti, including `Verified.multi_growth` for an arbitrary family of distinct unordered pairs of active alphabets. The independent argument for `first_transition` in Section 5 uses no representation theory.

In the matrix reductions of Sections 7.1–7.2, the content indicators alone suffice if either alphabet has one letter, as shown at the end of Section 5.3. This includes the dummy alphabet in Section 7.2. See `Verified.sharp_space` and `Multi.row_matrix` for the general slice argument.

See Sections 6, 8, 9.2 and 11.1 of the paper for the sources and their precise scope.
