module

public import CommonGeneratorThresholds.YoungDiagramBridge
public import CommonGeneratorThresholds.PartitionFamily
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

@[expose] public section
noncomputable section

namespace CommonGeneratorThresholds
open YoungDiagram TauCeti Finset
open scoped Classical

variable {n : ℕ} {x y z : ℕ → ℕ}

/-- A single degree function for all sizes. Values outside the set of partitions
play no role. -/
def tableauDegree (x : ℕ → ℕ) : ℕ :=
  if h : ∃ n, RowShape x n then standardCount h.choose_spec.diagram else 0

theorem RowShape.tableauDegree_eq (hx : RowShape x n) :
    tableauDegree x = standardCount hx.diagram := by
  have h : ∃ n, RowShape x n := ⟨n, hx⟩
  rw [tableauDegree, dite_eq_left h]
  exact congrArg standardCount (rowLen_injective
    (h.choose_spec.rowLen_diagram.trans hx.rowLen_diagram.symm))

/-- The extra cell of a cover is a removable corner. -/
theorem RowShape.erase_of_le (hx : RowShape x (n+1)) (hy : RowShape y n) (h : y ≤ x) :
    ∃ c ∈ hx.diagram.corners, hx.diagram.erase c = hy.diagram := by
  have hs := (hy.diagram_le hx).mpr h
  have ht : (hx.diagram.cells \ hy.diagram.cells).card = 1 := by
    rw [card_sdiff_of_subset (cells_subset_iff.mpr hs)]
    change hx.diagram.card - hy.diagram.card = 1
    rw [hx.card_diagram, hy.card_diagram]
    omega
  obtain ⟨c, hc⟩ := card_eq_one.mp ht
  have hdiff (d : ℕ × ℕ) : d ∈ hx.diagram ∧ d ∉ hy.diagram ↔ d = c := by
    rw [← mem_singleton, ← hc, mem_sdiff]
    rfl
  obtain ⟨hcx, hcy⟩ := (hdiff c).mpr rfl
  have hcorner : hx.diagram.IsCorner c := by
    refine (isCorner_def _ _).mpr ⟨hcx, fun hr => ?_, fun hb => ?_⟩
    · have he := (hdiff _).mp ⟨hr, fun hy' =>
        hcy (hy.diagram.up_left_mem le_rfl (Nat.le_succ _) hy')⟩
      exact Nat.succ_ne_self _ (congrArg Prod.snd he)
    · have he := (hdiff _).mp ⟨hb, fun hy' =>
        hcy (hy.diagram.up_left_mem (Nat.le_succ _) le_rfl hy')⟩
      exact Nat.succ_ne_self _ (congrArg Prod.fst he)
  refine ⟨c, mem_corners.mpr hcorner, ?_⟩
  apply SetLike.ext
  intro d
  rw [hcorner.mem_erase_iff]
  exact ⟨fun ⟨hd,hne⟩ => Classical.byContradiction fun hdy => hne ((hdiff d).mp ⟨hd,hdy⟩),
    fun hd => ⟨hs hd, fun he => hcy (he ▸ hd)⟩⟩

/-- Switch the order of the two indices in the Vandermonde product. -/
theorem RowShape.delta_eq_beta (hx : RowShape x n) (r : ℕ) :
    rowDelta x r = ∏ k ∈ range r, ∏ i ∈ Ico (k+1) r,
      (hx.diagram.betaNumber r k - hx.diagram.betaNumber r i) := by
  have h (k i : ℕ) : k ∈ range r ∧ i ∈ Ico (k+1) r ↔ k ∈ range i ∧ i ∈ range r := by
    simp only [mem_range, mem_Ico]
    omega
  rw [prod_comm' h, rowDelta]
  refine prod_congr rfl fun i hi => prod_congr rfl fun k hk => ?_
  rw [betaNumber_def, betaNumber_def, hx.rowLen_diagram]
  simp only [mem_range] at hi hk
  omega

theorem RowShape.frobenius_tableau (hx : RowShape x n) (r : ℕ) (hr : x r = 0) :
    tableauDegree x * rowFactorials x r = n.factorial * rowDelta x r := by
  have he : rowFactorials x r = ∏ i ∈ range r, (hx.diagram.betaNumber r i).factorial := by
    refine prod_congr rfl fun i hi => congrArg Nat.factorial ?_
    rw [betaNumber_def, hx.rowLen_diagram]
    rw [mem_range] at hi
    omega
  have h := standardCount_mul_prod_factorial_betaNumber hx.diagram ((hx.colLen_diagram r).mpr hr)
  rw [hx.card_diagram] at h
  rw [hx.tableauDegree_eq, he, hx.delta_eq_beta]
  exact h

theorem tableau_degrees : YoungDegrees tableauDegree where
  positive hx := by rw [hx.tableauDegree_eq]; exact standardCount_pos _
  bounded hx := by
    rw [hx.tableauDegree_eq, standardCount_eq_factorial_div_prod_hookLength, hx.card_diagram]
    exact Nat.div_le_self _ _
  row hx h := by
    rw [hx.tableauDegree_eq]
    exact standardCount_eq_one_of_colLen_le_one ((hx.colLen_diagram 1).mpr h)
  frobenius r hx hr := hx.frobenius_tableau r hr
  branching hx hy h := by
    obtain ⟨c,hc,he⟩ := hy.erase_of_le hx h
    have hp : 0 < hy.diagram.card := by rw [hy.card_diagram]; omega
    rw [hx.tableauDegree_eq, hy.tableauDegree_eq, standardCount_eq_sum_corners hp, ← he]
    exact single_le_sum (f := fun d => standardCount (hy.diagram.erase d))
      (fun _ _ => Nat.zero_le _) hc

theorem young_degrees : ∃ F, YoungDegrees F := ⟨tableauDegree, tableau_degrees⟩

variable {F : (ℕ → ℕ) → ℕ}

theorem young_standardCount (H : YoungDegrees F) (hx : RowShape x n) :
    F x = standardCount hx.diagram := by
  have he := congrFun ((degree_known H n).symm.trans (degree_known tableau_degrees n)) ⟨x, hx⟩
  exact he.trans hx.tableauDegree_eq

/-- Distinct one-box deletions account for disjoint sets of standard tableaux. -/
theorem young_branch_pair (H : YoungDegrees F) (hx : RowShape x (n+1))
    (hy : RowShape y n) (hz : RowShape z n) (hyx : y ≤ x) (hzx : z ≤ x) (hne : y ≠ z) :
    F y + F z ≤ F x := by
  obtain ⟨c,hc,he⟩ := hx.erase_of_le hy hyx
  obtain ⟨d,hd,hf⟩ := hx.erase_of_le hz hzx
  have hcd : c ≠ d := by
    rintro rfl
    exact hne (hy.rowLen_diagram.symm.trans
      ((congrArg YoungDiagram.rowLen (he.symm.trans hf)).trans hz.rowLen_diagram))
  have hp : 0 < hx.diagram.card := by rw [hx.card_diagram]; omega
  have hs : ({c, d} : Finset _) ⊆ hx.diagram.corners := insert_subset_iff.mpr
    ⟨hc, singleton_subset_iff.mpr hd⟩
  have heq := sum_le_sum_of_subset_of_nonneg
    (f := fun a => standardCount (hx.diagram.erase a)) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hcd, he, hf, ← standardCount_eq_sum_corners hp] at heq
  rw [young_standardCount H hy, young_standardCount H hz, young_standardCount H hx]
  exact heq

end CommonGeneratorThresholds
