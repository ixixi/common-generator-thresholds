module

public import CommonGeneratorThresholds.RawPoint

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Requests
open scoped Classical

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

/-- The empty support has price zero. No dummy position changes a price. -/
def RawPoint.profile (P : RawPoint ι) (S : Set ι) : ℝ :=
  if S.Nonempty then Real.logb 2 (P.eval (sharedBit S)) else 0

abbrev IncidentDigit (S : Set ι) (i : ι) := {b : Bool // i ∈ S ∨ b = false}

def incidentCopy (S : Set ι) (b : Bool) (i : ι) : IncidentDigit S i :=
  ⟨copyBit S b i,by by_cases h : i ∈ S <;> simp [copyBit,h]⟩

/-- The tensor of Definition 2.5 with a one-dimensional inactive leg.
On the empty set this is the unit. -/
def incidentBit (S : Set ι) : (∀ i, IncidentDigit S i) → ℚ :=
  if S.Nonempty then signals (incidentCopy S) else fun _ => 1

omit [Fintype ι] in
theorem incident_card (S : Set ι) (i : ι) :
    Fintype.card (IncidentDigit S i) = if i ∈ S then 2 else 1 := by
  by_cases h : i ∈ S <;> simp [IncidentDigit,h]

theorem RawPoint.profile_incident (P : RawPoint ι) (S : Set ι) :
    P.profile S = Real.logb 2 (P.eval (incidentBit S)) := by
  unfold profile incidentBit
  by_cases h : S.Nonempty
  · rw [ite_eq_left h,ite_eq_left h]
    apply congrArg (Real.logb 2)
    apply le_antisymm
    · exact P.transfer (incidentCopy S) (copyBit S) (fun _ => Subtype.val) (fun _ _ => rfl)
    apply P.transfer (copyBit S) (incidentCopy S) (fun i b => incidentCopy S b i)
    intro b i
    apply Subtype.ext
    by_cases hi : i ∈ S <;> simp [copyBit,incidentCopy,hi]
  rw [ite_eq_right h,ite_eq_right h]
  let E (i) : IncidentDigit S i ≃ Unit :=
    Fintype.equivOfCardEq (by rw [incident_card,ite_eq_right (fun hi => h ⟨i,hi⟩)]; simp)
  have he : P.eval (fun _ : ∀ i, IncidentDigit S i => (1:ℚ)) = 1 :=
    (P.reindex (fun _ : ι → Unit => (1:ℚ)) E).trans P.constant
  rw [he]
  simp

def rawProfiles (ι : Type) : Set (Profile ι) :=
  {p | ∃ _ : Fintype ι, ∃ P : RawPoint ι, P.profile = p}

theorem raw_profiles_eq (ι : Type) [f₀ : Fintype ι] :
    rawProfiles ι = Set.range (RawPoint.profile (ι:=ι)) := by
  ext p
  constructor
  · rintro ⟨inst,P,rfl⟩
    obtain rfl := Subsingleton.elim inst f₀
    exact ⟨P,rfl⟩
  rintro ⟨P,rfl⟩
  exact ⟨inferInstance,P,rfl⟩

theorem raw_profiles_small (ι : Type) [Fintype ι] [Subsingleton ι] : rawProfiles ι = ∅ := by
  rw [raw_profiles_eq]
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨P,_⟩
  obtain ⟨i,j,h⟩ := P.vertices.exists_pair_ne
  exact h (Subsingleton.elim i j)

theorem RawPoint.bit_pos (P : RawPoint ι) {S : Set ι} (hS : S.Nonempty) :
    0 < P.eval (sharedBit S) := zero_lt_one.trans_le (P.entry _ (sharedBit_entry hS))

theorem RawPoint.profile_nonneg (P : RawPoint ι) (S : Set ι) : 0 ≤ P.profile S := by
  rw [profile]; split
  · rename_i h
    exact Real.logb_nonneg (by norm_num) (P.entry _ (sharedBit_entry h))
  exact le_rfl

theorem RawPoint.profile_mono (P : RawPoint ι) : Monotone P.profile := by
  intro S T h
  by_cases hs : S.Nonempty
  · rw [profile,profile,ite_eq_left hs,ite_eq_left (hs.mono h)]
    exact Real.logb_le_logb_of_le (by norm_num) (P.bit_pos hs) (P.bit_mono h)
  rw [profile,ite_eq_right hs]
  exact P.profile_nonneg _

theorem RawPoint.profile_full (P : RawPoint ι) : P.profile Set.univ = 1 := by
  let := P.vertices
  rw [profile,ite_eq_left Set.univ_nonempty,P.bit_full]
  exact Real.logb_self_eq_one (by norm_num)

theorem RawPoint.profile_singleton (P : RawPoint ι) (i : ι) : P.profile {i} = 0 := by
  rw [profile,ite_eq_left (Set.singleton_nonempty i),P.bit_singleton]
  simp

theorem RawPoint.profile_bounds (P : RawPoint ι) (S : Set ι) :
    0 ≤ P.profile S ∧ P.profile S ≤ 1 :=
  ⟨P.profile_nonneg _,(P.profile_mono (Set.subset_univ S)).trans_eq P.profile_full⟩

/-- A separate slot for every occurrence, including parallel labels. -/
theorem broadcast_bits (w : J → ι → Prop) :
    broadcast false w ℚ = fun x => ∏ j, sharedBit (w j) (fun i => x i j) := by
  funext x
  unfold sharedBit signals broadcast
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split
  · rename_i h
    symm; apply Finset.prod_eq_one
    intro j _
    apply ite_eq_left
    funext i
    exact congrFun (congrFun h i) j
  rename_i h
  symm
  by_contra hne
  apply h
  funext i j
  have he : copyBit (w j) (y j) = fun i => x i j := by
    by_contra h'
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right h'))
  exact congrFun he i

theorem RawPoint.broadcast_price (P : RawPoint ι) [DecidableEq J]
    {w : J → ι → Prop} (hw : ∀ j, ∃ i, w j i) :
    Real.logb 2 (P.eval (broadcast false w ℚ)) = edgePrice P.profile w := by
  rw [broadcast_bits,P.multiplicative (I:=fun _ : J => fun _ => Bool)
    (fun j => sharedBit (w j)),Real.logb_prod _ (fun j => P.eval (sharedBit (w j))) (fun j _ => (P.bit_pos (S:=w j) (hw j)).ne')]
  exact Finset.sum_congr rfl fun j _ => (ite_eq_left (show Set.Nonempty (w j) from hw j)).symm

omit [Fintype ι] [Fintype κ] in
theorem grouped_signals (g : ι → κ) (S : Set ι) :
    groupedArray g (sharedBit S) =
      signals (I:=fun v => {i // g i = v} → Bool)
        (fun b _ i => copyBit S b i.val) := by
  funext x
  unfold groupedArray sharedBit signals
  refine Finset.sum_congr rfl (fun b _ => if_congr ?_ rfl rfl)
  constructor
  · intro h
    funext v i
    rcases i with ⟨i,rfl⟩
    exact congrFun h i
  intro h
  funext i
  exact congrFun (congrFun h (g i)) ⟨i,rfl⟩

omit [Fintype ι] in
theorem RawPoint.grouped_bit (P : RawPoint κ) (g : ι → κ) [Fintype ι] (S : Set ι) :
    P.eval (groupedArray g (sharedBit S)) = P.eval (sharedBit (g '' S)) := by
  rw [grouped_signals]
  let f (b : Bool) (v : κ) (i : {i // g i=v}) := copyBit S b i.val
  apply le_antisymm
  · apply P.transfer (copyBit (g '' S)) f (fun _ b i => copyBit S b i.val)
    intro b v; funext i
    by_cases hi : i.val ∈ S
    · have hv : v ∈ g '' S := ⟨i.val,hi,i.property⟩
      simp [copyBit,f,hi,hv]
    simp [copyBit,f,hi]
  apply P.transfer f (copyBit (g '' S)) (fun _ x => decide (∃ i, x i = true))
  intro b v
  have h : (∃ i : {i // g i=v}, f b v i = true) ↔ v ∈ g '' S ∧ b=true := by
    simp only [f,copyBit]
    constructor
    · rintro ⟨i,h⟩
      by_cases hi : i.val ∈ S
      · exact ⟨⟨i.val,hi,i.property⟩,by simpa [hi] using h⟩
      simp [hi] at h
    rintro ⟨⟨i,hi,rfl⟩,rfl⟩
    exact ⟨⟨i,rfl⟩,by simp [hi]⟩
  by_cases hv : v ∈ g '' S <;> simp [h,copyBit,hv]

end CommonGeneratorThresholds
