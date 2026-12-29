module

public import CommonGeneratorThresholds.Star

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor Word Requests Filter
open scoped Classical
universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {n : ℕ} {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {m : (∀ i, I i) → ℕ}
  {s : ℝ} {K : Type*} [Field K]

abbrev Extras (z : ∀ i, I i) (i : ι) := {a : I i // a ≠ z i}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem extras_card (z : ∀ i, I i) (i : ι) :
    Fintype.card (Extras z i) = Fintype.card (I i) - 1 := by
  rw [Fintype.card_subtype_compl (fun a => a = z i)]
  simp

theorem profile_bound {α : Type} [Fintype α] [DecidableEq α] (z : α) (n : ℕ) :
    Fintype.card (Sym α n) ≤ (n+1)^Fintype.card {a // a ≠ z} := by
  let v := fun (s : Sym α n) (a : {a // a ≠ z}) =>
    (⟨Multiset.count a.val (s : Multiset α),Nat.lt_succ_of_le
      ((Multiset.count_le_card _ _).trans_eq s.prop)⟩ : Fin (n+1))
  have hsum (s : Sym α n) :
      Multiset.count z (s : Multiset α) +
        ∑ a ∈ Finset.univ.erase z, Multiset.count a (s : Multiset α) = n := by
    rw [Finset.add_sum_erase _ (fun a => Multiset.count a (s : Multiset α)) (Finset.mem_univ z)]
    exact (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans s.prop
  have hi : Function.Injective v := by
    intro s t h
    have he (a : α) (ha : a ≠ z) :
        Multiset.count a (s : Multiset α) = Multiset.count a (t : Multiset α) :=
      congrArg Fin.val (congrFun h ⟨a,ha⟩)
    refine Sym.ext (Multiset.ext.mpr fun a => ?_)
    by_cases ha : a = z
    · subst a
      have hh := hsum s
      rw [Finset.sum_congr rfl (fun b hb => he b (Finset.mem_erase.mp hb).1)] at hh
      exact Nat.add_right_cancel (hh.trans (hsum t).symm)
    exact he a ha
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective v hi

def allIncidences (K : Type*) [Field K] (n : ℕ) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
    (p : ∀ i, Sym (I i) n) := pad p (unlabelled p z K m)

/-- A digit check on a word is independent of the other legs' contents. -/
def localTest (n : ℕ) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
    (i : ι) (x : Fin n → I i) (y : Tickets m → Fin n) : Prop :=
  let b := fun j => (canonical m (default : ∀ v, Sym Unit (m v)) j,y j)
  ((∀ j k, b j = b k → incidenceGraph z m j i → incidenceGraph z m k i → j = k) ∧
      ∀ j, incidenceGraph z m j i → ∃ a, digitEmbedding n a = b j ∧ j.1 i = x a) ∧
     ∀ j : Tickets m, j.1 i ≠ z i →
       ∃ t : Sym (Fin n) (m j.1), highDigit (digitEmbedding n) t  = (default : ∀ v, Sym Unit (m v)) j.1 ∧
         lowDigit (digitEmbedding n) t = fun r => y ⟨j.1,r⟩


def localCheck (K : Type*) [Field K] (n : ℕ) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
    (i : ι) (x : Fin n → I i) (y : Tickets m → Fin n) : K :=
  if localTest n z m i x y then 1 else 0

def localContent (K : Type*) [Field K] (n : ℕ) (z : ∀ i, I i) (m : (∀ i, I i) → ℕ)
    (i : ι) (x : Fin n → I i) (v : Sym (I i) n × (Tickets m → Fin n)) : K :=
  ∑ x' : Content v.1, localCheck K n z m i x'.val v.2 * (if x = x'.val then 1 else 0)

theorem simultaneous_map (K : Type*) [Field K] (hg : shared z (M := Tickets m) Sigma.fst)
    (d : Fin n) (p : ∀ i, Sym (I i) n) :
    allIncidences K n z m p =
      localMap (joint (fun i => Sym (I i) n) (sharing d z K m) p) (localContent K n z m) := by
  rw [allIncidences,oneDigit_restriction p z m K hg d,pad,localMap_comp,joint_local]
  congr 1

abbrev plusGraph (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) :=
  starEdges (Extras z) (incidenceGraph z m)

def starRank (z : ∀ i, I i) (m : (∀ i, I i) → ℕ) (n : ℕ) : ℕ :=
  if h : 0 < n then rank (broadcast (⟨0,h⟩ : Fin n) (plusGraph z m) ℚ) else 0

theorem star_slices_upper (hg : shared z (M := Tickets m) Sigma.fst) (hn : 0 < n) :
    rank (sliceFamily (allIncidences ℚ n z m)) ≤
      rank (broadcast false (plusGraph z m) ℚ) * starRank z m n := by
  let d : Fin n := ⟨0,hn⟩
  let r : Fin (2*n) := ⟨0,by omega⟩
  have hw := incident hg
  have hs := star_incident (Extras z) hw
  have hF (i : ι) : Nonempty (Sym (I i) n ↪ (Extras z i → Fin (2*n))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (profile_bound (z i) n).trans (Nat.pow_le_pow_left (by omega) _)
  let e := fun i => (hF i).some
  refine (slice_transport _ _ id _ (simultaneous_map ℚ hg d)).trans ?_
  obtain ⟨f,hf⟩ := width_pull ℚ hw d r (by simp; omega)
  unfold sharing
  rw [hf]
  refine (joint_mono _ f e).trans ?_
  rw [(star_ranks ℚ (Extras z) r hw).1,starRank,dite_eq_left hn]
  exact width_mul ℚ hs r false d (by simp)

variable [∀ i, Nonempty (I i)]

theorem word_price_upper (hn : Ready.{u} I s n) :
    wordCost.{u} I n ((n:ℝ)^s) ≤ ∑ a ∈ (groups_finite I s).toFinset,
      rank (broadcast false (plusGraph a.1 a.2) ℚ) * starRank a.1 a.2 n := by
  choose Z hZ using fun p : ∀ i, Sym (I i) n => frequent p
  let T := (groups_finite I s).toFinset
  choose S hs hc using fun a : (∀ i, I i) × ((∀ i, I i) → ℕ) =>
    cover_of_slices (allIncidences ℚ n a.1 a.2)
  let U := T.biUnion S
  have hu : Covers (hull (fullFamily.{u} I n) ((n:ℝ)^s)) U := by
    refine ⟨?_,?_⟩
    · intro y hy
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hy
      exact (hs a).1 y ha
    rw [polynomial_hull hn (Z := Z) hZ]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,m⟩,rfl⟩
    have ha : (Z p,m.val) ∈ T := (groups_finite I s).mem_toFinset.mpr m.property.1
    change allIncidences ℚ n (Z p) m.val p ∈ Submodule.span ℚ (U : Set _)
    have hsub : (S (Z p,m.val) : Set ((∀ i, Fin n → I i) → ℚ)) ⊆ (U : Set ((∀ i, Fin n → I i) → ℚ)) := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨_,ha,hy⟩
    have hle := Submodule.span_mono (R := ℚ) hsub
    have hmem := (hs (Z p,m.val)).2 (show allIncidences ℚ n (Z p) m.val p ∈ Submodule.span ℚ
      (Set.range (allIncidences ℚ n (Z p) m.val)) from Submodule.subset_span (Set.mem_range_self p))
    exact hle hmem
  have hb : U.card ≤ ∑ a ∈ T, (S a).card := Finset.card_biUnion_le
  apply le_trans ((commonCost_le hu).trans hb)
  apply Finset.sum_le_sum
  intro a ha
  exact (hc a).trans (star_slices_upper (z := a.1) (m := a.2) (n := n) ((groups_finite I s).mem_toFinset.mp ha).1
    ((widthFactor_pos I s).trans_le hn.1))

end CommonGeneratorThresholds
