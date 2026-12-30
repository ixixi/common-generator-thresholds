module

public import CommonGeneratorThresholds.LowDegreeInduction
public import CommonGeneratorThresholds.YoungDegreesProof

@[expose] public section
namespace CommonGeneratorThresholds

variable {F : (ℕ → ℕ) → ℕ} {n j : ℕ} {x : ℕ → ℕ}

/-- The low-degree input for the very same degree function used at every size. -/
theorem low_degrees (H : YoungDegrees F) : LowDegrees F :=
  low_degrees_of_branch H (young_branch_pair H)

/-- At a length of at least nine, the two lowest degree classes contain exactly
the row, the standard shape and their respective transposes. -/
theorem low_degree_labels (H : YoungDegrees F) (hn : 9 ≤ n) (hx : RowShape x n) :
    (F x = 1 ↔ x = rowPair n 0 ∨ x = columnPair n 0) ∧
    (F x = n - 1 ↔ x = rowPair n 1 ∨ x = columnPair n 1) := by
  obtain ⟨hr,hs,_⟩ := degree_pair H hn
  have ha : x = rowPair n 0 ∨ x = columnPair n 0 → F x = 1 := by
    rintro (rfl|rfl)
    · exact hr
    · rw [young_conjugate H (by omega),hr]
  have hb : x = rowPair n 1 ∨ x = columnPair n 1 → F x = n - 1 := by
    rintro (rfl|rfl)
    · exact hs
    · rw [young_conjugate H (by omega),hs]
  have hc (h : F x < secondDegree n) :
      (x = rowPair n 0 ∨ x = columnPair n 0) ∨ (x = rowPair n 1 ∨ x = columnPair n 1) := by
    obtain ⟨k,hk,he⟩ := (low_degrees H).small hn x hx h
    interval_cases k
    · exact .inl he
    · exact .inr he
  have hd := second_degree_gt hn
  refine ⟨⟨fun h => ?_, ha⟩, ⟨fun h => ?_, hb⟩⟩
  · exact (hc (by omega)).resolve_right (fun he => by have := hb he; omega)
  · exact (hc (by omega)).resolve_left (fun he => by have := ha he; omega)

/-- The transpose has precisely as many rows as the original first row has cells. -/
theorem column_pair_count (h : 2 * j ≤ n) :
    rowCount (columnPair n j) n = n - j := by
  have hr := rowCount_iff (LowDegree.column_shape h)
  apply le_antisymm ((hr _).mpr (by unfold columnPair; split_ifs <;> omega))
  by_contra! hlt
  have he := (hr _).mp le_rfl
  generalize rowCount (columnPair n j) n = k at hlt he
  unfold columnPair at he
  split_ifs at he

/-- The degree at the excluded upper endpoint is attained. -/
theorem low_degree_endpoint (H : YoungDegrees F) (hn : 9 ≤ n) :
    F (rowPair n 2) = secondDegree n ∧ F (columnPair n 2) = secondDegree n := by
  have he := (degree_pair H hn).2.2.trans (second_degree_eq hn)
  exact ⟨he,(young_conjugate H (by omega)).trans he⟩

end CommonGeneratorThresholds
