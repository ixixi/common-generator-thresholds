module

public import CommonGeneratorThresholds.MultiWindowDual

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds.Multi
open InvariantTensorRank Tensor Word Equiv Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {h : ℕ}

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [CharZero K] {Z : ∀ i, Reference (I i) h}

def atom (K : Type*) [Field K] (q : Label Z) (t : ι → Fin (h+1)) (x : ∀ i, Fin (h+1) → I i) :=
  ∏ i, factor K (q i) (t i) (x i)

def point (K : Type*) [Field K] (q : Label Z) (y : marks q → Fin h) :=
  atom K q (fill (Fin.last h) (fun i : marks q => (y i).castSucc))

def model (K : Type*) [Field K] (Z : ∀ i, Reference (I i) h) :=
  Submodule.span K {X | ∃ (q : Label Z) (y : marks q → Fin h), X = point K q y}

omit [CharZero K] in
theorem atom_eq_point (q : Label Z) (y : ι → Fin h) :
    atom K q (fun i => (y i).castSucc) = point K q (fun i => y i) := by
  funext x
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ marks q
  · simp [fill,hi]
  simp [marks] at hi
  cases e : q i with
  | inl p => rfl
  | inr u => simp [e] at hi

omit [CharZero K] in
theorem coordinate_point (hh : 3 ≤ h) (p : ∀ i, Coord (Z i)) :
    (fun x => ∏ i, coordMap K true (Z i) (Pi.single (p i) 1) (x i)) ∈ model K Z := by
  let d : Fin h := ⟨0,by omega⟩
  let q : Label Z := fun i => slotOf (p i)
  let y : ι → Fin h := fun i => Sum.elim (fun _ => d) Prod.snd (p i)
  have he (i : ι) : loc (q i) (y i) = p i := by
    simp only [q,y]
    cases p i <;> rfl
  apply Submodule.subset_span
  refine ⟨q,fun i => y i,?_⟩
  rw [← atom_eq_point q y]
  funext x
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [basis_factor,he]

theorem dual_restore (Z : ∀ i, Reference (I i) h) {X : (∀ i, Fin (h+1) → I i) → K}
    (hx : ∀ i x, row X i x ∈ LinearMap.range (coordMap K true (Z i))) :
    induce (induce X (fun i => dual K (Z i))) (fun i => coordMap K true (Z i)) = X := by
  rw [induce_comp]
  funext x
  let L := fun i => (coordMap K true (Z i)).comp (dual K (Z i))
  refine Eq.trans ?_ (Eq.trans (test_congr X (fun i t => L i (Pi.single t 1) (x i)) _ ?_) (test_delta X x))
  · unfold induce localMap test
    congr!
    funext t
    dsimp [L]; congr!
  intro i y
  let w := row X i y
  have hw : (∑ t, w t • Pi.single t (1:K)) = w := by
    funext a
    simp [Pi.single_apply,Finset.sum_apply]
  have he := congrArg (fun v => L i v (x i)) hw
  have hl : L i w = w := by
    obtain ⟨c,hc⟩ := hx i y
    change coordMap K true (Z i) (dual K (Z i) (row X i y)) = row X i y
    rw [← hc,dual_apply]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,hl] at he
  simpa [w] using he

theorem model_mem [∀ i, Nonempty (I i)] (HS : MatrixSpectrumInput) (hn : 9 ≤ h+1)
    (hd : ∀ i, Fintype.card (I i) + 2 ≤ h+1) (Z : ∀ i, Reference (I i) h)
    {X : (∀ i, Fin (h+1) → I i) → K} (hi : Invariant X)
    (hx : asymptoticRank X < secondDegree (h+1)) : X ∈ model K Z := by
  let C := induce X (fun i => dual K (Z i))
  have he : X = ∑ p, C p • (fun x => ∏ i, coordMap K true (Z i) (Pi.single (p i) 1) (x i)) := by
    refine (dual_restore Z (row_window HS hn hd Z hi hx)).symm.trans ?_
    funext x
    simp only [induce,localMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,C]
    congr!
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (coordinate_point (by omega) _)

end CommonGeneratorThresholds.Multi
