module

public import CommonGeneratorThresholds.Cutoff

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {n : ℕ} {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {m : (∀ i, I i) → ℕ}
  {s : ℝ} {K : Type u} [Field K]

/-- No artificial length cutoff occurs in the list. -/
def level (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (s : ℝ) :
    Set ((∀ i, I i) → ℕ) := {m | (z,m) ∈ groups I s ∧ feasible p z m}

theorem level_subset : level p z s ⊆ {m | eligible p z (⌈s⌉₊ * Fintype.card ι) m} :=
  fun _ hm => ⟨short_of_tau hm.1.1 hm.1.2, hm.1.1, hm.2⟩

instance levelFinite (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (s : ℝ) :
    Fintype (level p z s) := ((finite_eligible p z _).subset level_subset).fintype

def blockEntry (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
    (s : ℝ) (m : level p z s) := unlabelled p z K m.val

def blockSet (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) (s : ℝ) :=
  {X : (∀ i, Content (p i)) → K | contentInvariant p X ∧ asymptoticRank X ≤ (n:ℝ)^s}

def fullSet (K : Type*) [Field K] (I : ι → Type) [∀ i, Fintype (I i)] (n : ℕ) (s : ℝ) :=
  {X : (∀ i, Fin n → I i) → K | Invariant X ∧ asymptoticRank X ≤ (n:ℝ)^s}

abbrev Index {n : ℕ} (Z : (∀ i, Sym (I i) n) → ∀ i, I i) (s : ℝ) :=
  Σ p, level p (Z p) s

def entry (K : Type*) [Field K] {Z : (∀ i, Sym (I i) n) → ∀ i, I i} {s : ℝ}
    (a : Index Z s) := pad a.1 (blockEntry K a.1 (Z a.1) s a.2)

variable [∀ i, Nonempty (I i)]

omit [∀ i, Nonempty (I i)] in
theorem incidence_bound (K : Type*) [Field K] [CharZero K] (hn : 1 ≤ n)
    (hm : (z,m) ∈ groups I s) :
    unlabelled p z K m ∈ blockSet K p s ∧ pad p (unlabelled p z K m) ∈ fullSet K I n s := by
  let d : Fin n := ⟨0,hn⟩
  obtain ⟨hi,_,h⟩ := oneDigit_bounds p z m K hm.1 d
  unfold sharing at h
  rw [width_rate K (incident hm.1),Fintype.card_fin] at h
  have hl := h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hm.2)
  exact ⟨⟨unlabelled_invariant K hm.1, (pad_ranks _ _).2.symm.le.trans hl⟩,hi,hl⟩

theorem block_independent (K : Type*) [Field K] (hn : widthFactor I s ≤ n)
    (hz : regular p z) : LinearIndependent K (blockEntry K p z s) := by
  have h : ∀ i, ⌈s⌉₊ * Fintype.card ι * 2^Fintype.card ι * Fintype.card (I i) ≤ n := by
    simpa using extraction_size (q := 1) (I := I) (s := s) (n := n) (by simpa using hn)
  exact (unlabelled_independent K hz h).mono level_subset

theorem block_expansion [CharZero K] (hn : Ready.{u} I s n) (hz : regular p z)
    {X : (∀ i, Content (p i)) → K} (hx : X ∈ blockSet K p s) :
    X ∈ Submodule.span K (Set.range (blockEntry K p z s)) := by
  have h1 := (widthFactor_pos I s).trans_le hn.1
  have hle : (n:ℝ)^s ≤ (n:ℝ)^⌈s⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from h1)) (Nat.le_ceil _)
  obtain ⟨S,c,hs,he⟩ := hn.2.2 K p z X hz hx.1 (hx.2.trans hle)
  let d : Fin (n / widthFactor I s) := ⟨0,(width_floor (widthFactor_pos I s) hn.1).1⟩
  refine he.symm ▸ ?_ -- use the actual coefficients of the short expansion
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  obtain ⟨hl,hg,hf⟩ := (hs m hm).1
  have hh := extraction_size (I := I) (s := s) (Nat.div_mul_le_self n (widthFactor I s))
  have h := (unlabelled_lower d hz hs he (by simpa using hh) hm).2
  unfold sharing at h
  rw [width_rate K (incident hg),Fintype.card_fin] at h
  exact Submodule.subset_span ⟨⟨m,⟨hg, hn.2.1 z m hg hl (h.trans hx.2)⟩,hf⟩,rfl⟩

theorem block_span_eq (K : Type u) [Field K] [CharZero K] (hn : Ready.{u} I s n)
    (hz : regular p z) :
    LinearIndependent K (blockEntry K p z s) ∧
    Set.range (blockEntry K p z s) ⊆ blockSet K p s ∧
    Submodule.span K (blockSet K p s) = Submodule.span K (Set.range (blockEntry K p z s)) := by
  have h : Set.range (blockEntry K p z s) ⊆ blockSet K p s := by
    rintro _ ⟨m,rfl⟩
    exact (incidence_bound K ((widthFactor_pos I s).trans_le hn.1) m.property.1).1
  exact ⟨block_independent K hn.1 hz,h,le_antisymm
    (Submodule.span_le.mpr fun _ hx => block_expansion hn hz hx) (Submodule.span_mono h)⟩

variable {Z : (∀ i, Sym (I i) n) → ∀ i, I i}

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem restrict_mem {X : (∀ i, Fin n → I i) → K} (hx : X ∈ fullSet K I n s)
    (p : ∀ i, Sym (I i) n) : pull X (fun _ x => x.val) ∈ blockSet K p s :=
  ⟨fun σ x => hx.1 σ (fun i => (x i).val), (asymptotic_pull _ _).trans hx.2⟩

theorem padded_independent (K : Type*) [Field K] (hn : widthFactor I s ≤ n)
    (hz : ∀ p, regular p (Z p)) : LinearIndependent K (entry K (Z := Z) (s := s)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨p,m⟩
  apply (Fintype.linearIndependent_iff.mp (block_independent K hn (hz p)))
    (fun a => c ⟨p,a⟩) _ m
  funext x
  have hh := congrFun hc (fun i => (x i).val)
  rw [Fintype.sum_sigma, Finset.sum_apply, Fintype.sum_eq_single p] at hh
  · simpa only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, entry,
      show ∀ y : (∀ i, Content (p i)) → K, pad p y (fun i => (x i).val) = y x
        from fun y => congrFun (unpad p y) x] using hh
  intro q hq
  have he : (fun i => profile (x i).val) ≠ q := by rw [funext fun i => (x i).property]; exact Ne.symm hq
  simp [Finset.sum_apply, entry, pad_apply, he]

omit [Nonempty ι] [∀ i, Nonempty (I i)] in
theorem pad_mem_span {X : (∀ i, Content (p i)) → K}
    (hx : X ∈ Submodule.span K (Set.range (blockEntry K p (Z p) s))) :
    pad p X ∈ Submodule.span K (Set.range (entry K (Z := Z) (s := s))) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m,rfl⟩ := hy
    exact Submodule.subset_span ⟨⟨p,m⟩,rfl⟩
  | zero =>
    rw [show pad p (0 : (∀ i, Content (p i)) → K) = 0 by ext; simp [pad_apply]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show pad p (x+y) = pad p x + pad p y by ext; simp [pad_apply]; split <;> simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show pad p (c • x) = c • pad p x by ext; simp [pad_apply]]
    exact Submodule.smul_mem _ _ hx

theorem span_at_length (K : Type u) [Field K] [CharZero K] (hn : Ready.{u} I s n)
    (hz : ∀ p, regular p (Z p)) :
    LinearIndependent K (entry K (Z := Z) (s := s)) ∧
    Set.range (entry K (Z := Z) (s := s)) ⊆ fullSet K I n s ∧
    Submodule.span K (fullSet K I n s) =
      Submodule.span K (Set.range (entry K (Z := Z) (s := s))) := by
  have h : Set.range (entry K (Z := Z) (s := s)) ⊆ fullSet K I n s := by
    rintro _ ⟨⟨p,m⟩,rfl⟩
    exact (incidence_bound K ((widthFactor_pos I s).trans_le hn.1) m.property.1).2
  refine ⟨padded_independent K hn.1 hz,h,le_antisymm
    (Submodule.span_le.mpr fun X hx => ?_) (Submodule.span_mono h)⟩
  change X ∈ Submodule.span K _
  rw [pad_sum X]
  exact Submodule.sum_mem _ (fun p _ =>
    pad_mem_span (block_expansion hn (hz p) (restrict_mem hx p)))

theorem polynomial_span_eq (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] (s : ℝ) :
    ∀ᶠ n in atTop, ∀ (K : Type u) [Field K] [CharZero K]
        (Z : (∀ i, Sym (I i) n) → ∀ i, I i), (∀ p, regular p (Z p)) →
      LinearIndependent K (entry K (Z := Z) (s := s)) ∧
      Set.range (entry K (Z := Z) (s := s)) ⊆ fullSet K I n s ∧
      Submodule.span K (fullSet K I n s) =
        Submodule.span K (Set.range (entry K (Z := Z) (s := s))) := by
  filter_upwards [eventually_ready.{u} I s] with n hn
  exact fun K _ _ _ hz => span_at_length K hn hz

end CommonGeneratorThresholds
