module

public import CommonGeneratorThresholds.RawTagWeights

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.CP.Separation
open InvariantTensorRank Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] {i j : ι} {M : ℕ} {I : ι → Type}

theorem width_split (hij : i ≠ j) (a : ι → ℕ) :
    width i a = (∑ k ∈ shared i j, a k) + a j := by
  unfold width shared
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)]

def degree (i j k : ι) (g u : Fin M) : ℕ :=
  if k = i then (shared i j).card * g.val + u.val else if k = j then u.val else g.val

/-- The two selected legs carry a fresh pair of digits. The other legs
use their polynomial degrees to indicate the proposed common block. -/
def coord (hij : i ≠ j) (k : ι) (g u : Fin M) : Fin (width i (fun _ => M - 1) + 1) :=
  ⟨degree i j k g u, by
    rw [width_split hij, Finset.sum_const, smul_eq_mul]
    have hm := Nat.mul_le_mul_left (shared i j).card (show g.val ≤ M - 1 by omega)
    unfold degree
    split_ifs <;> omega⟩

theorem poly_coord (hij : i ≠ j) (g u : ι → Fin M) :
    poly i (fun _ => M - 1) _ (fun k => coord hij k (g k) (u k)) =
      if balanced i j g u then 1 else 0 := by
  unfold poly
  have h : ∀ k, k ≠ i → (coord hij k (g k) (u k)).val ≤ M - 1 := by
    intro k hki
    simp only [coord, degree, ite_eq_right hki]
    split <;> omega
  refine if_congr ?_ rfl rfl
  rw [and_iff_right h, width_split hij (fun k => (coord hij k (g k) (u k)).val)]
  have e : ∑ k ∈ shared i j, (coord hij k (g k) (u k)).val =
      ∑ k ∈ shared i j, (g k).val := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hki,hkj⟩ := mem_shared.mp hk
    simp [coord,degree,hki,hkj]
  rw [e]
  simp [balanced,coord,degree,hij.symm]

def padded (i j : ι) (u : ι → Fin M) : Prop :=
  ∀ k, k ≠ i → k ≠ j → (u k).val = 0

theorem tag_coord (i j : ι) (A : Fin M → (∀ k, I k) → ℚ)
    (g u : ι → Fin M) (a : ∀ k, I k) :
    tag i j A (fun k => ((if k = i ∨ k = j then g k else u k),a k)) =
      if g i = g j ∧ padded i j u then A (g i) a else 0 := by
  simp only [tag, true_or, or_true, ite_true]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  constructor <;> intro h k hki hkj <;> simpa [hki,hkj] using h k hki hkj

def source (i j : ι) (A : Fin M → (∀ k, I k) → ℚ) (x : ∀ k, Fin M × I k × Fin M) : ℚ :=
  if (x i).1 = (x j).1 ∧ padded i j (fun k => (x k).2.2) ∧
      balanced i j (fun k => (x k).1) (fun k => (x k).2.2) then
    A (x i).1 (fun k => (x k).2.1)
  else 0

def extract (hij : i ≠ j) (k : ι) (x : Fin M × I k × Fin M) :
    (Fin M × I k) × Fin (width i (fun _ => M - 1) + 1) :=
  (((if k = i ∨ k = j then x.1 else x.2.2),x.2.1),coord hij k x.1 x.2.2)

theorem source_eq (hij : i ≠ j) (A : Fin M → (∀ k, I k) → ℚ) :
    source i j A = pull (box (tag i j A) (poly i (fun _ => M - 1)
      (width i (fun _ => M - 1) + 1))) (extract (I:=I) hij) := by
  funext x
  simp only [pull,box,extract]
  rw [tag_coord i j A (fun k => (x k).1) (fun k => (x k).2.2) (fun k => (x k).2.1),
    poly_coord hij (fun k => (x k).1) (fun k => (x k).2.2)]
  unfold source
  split_ifs <;> simp_all

theorem source_le [∀ k, Fintype (I k)] (P : RawPoint ι)
    (hij : i ≠ j) (A : Fin M → (∀ k, I k) → ℚ) :
    P.eval (source i j A) ≤ P.eval (tag i j A) * value P i (fun _ => M - 1) := by
  unfold value
  rw [source_eq hij, ← P.binary]
  exact P.pull_bound _ _

end CommonGeneratorThresholds.CP.Separation
