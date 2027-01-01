module

public import CommonGeneratorThresholds.GraphSplit
public import CommonGeneratorThresholds.RawGrouping
public import CommonGeneratorThresholds.RawSpectrum
public import CommonGeneratorThresholds.RawPointBridge
public import OAI.LinearAlgebra.SpectralBooks.CutSpectrum

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds.GraphSplit
open Finset
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {ι : Type} [Fintype ι]
section
variable [DecidableEq ι]

/-- Each proper cut occurs as a raw profile. Only the existence of a
two-site spectral point is needed, since its profile is forced. -/
theorem realize (U : Finset ι) (hu : U.Nonempty) (hv : Uᶜ.Nonempty) :
    ∃ P : RawPoint ι, ∀ i j, P.profile {i,j} = arc U i j + arc U j i := by
  let g (i : ι) := decide (i ∈ U)
  have hg : Function.Surjective g := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    rintro (_|_)
    · exact ⟨b,by simp [g,mem_compl.mp hb]⟩
    · exact ⟨a,by simp [g,ha]⟩
  obtain ⟨f,hf⟩ := spectrum_nonempty.{0} Bool ℚ
  let Q := fromSite ⟨f,hf⟩
  obtain ⟨P,hP⟩ := raw_grouping Q g hg
  have he (S : Set ι) : P.profile S = Q.profile (g '' S) := by
    by_cases h : S.Nonempty
    · rw [RawPoint.profile,RawPoint.profile,ite_eq_left h,ite_eq_left (h.image g), hP,Q.grouped_bit]
    rw [RawPoint.profile,RawPoint.profile,ite_eq_right h,ite_eq_right (fun h' => h (Set.image_nonempty.mp h'))]
  have ht : ({true,false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  have hs : ({false,true} : Set Bool) = Set.univ := by rw [Set.pair_comm,ht]
  have hp : Q.profile {true,false} = 1 := ht.symm ▸ Q.profile_full
  have hq : Q.profile {false,true} = 1 := hs.symm ▸ Q.profile_full
  refine ⟨P, fun i j => ?_⟩
  rw [he,Set.image_insert_eq,Set.image_singleton]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [g,arc,hi,hj,Q.profile_singleton,hp,hq]

theorem cap_twice (U : Finset ι) {W : Table ι} (h : ∀ i j, W i j = W j i) :
    2 * cap W U = cost W (fun i j => arc U i j + arc U j i) := by
  simp only [cap,cost,mul_add,sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]

end
theorem cap_mem [LinearOrder ι] {W : Table ι} (h : ∀ i j, W i j = W j i)
    (U : Finset ι) (hu : U.Nonempty) (hv : Uᶜ.Nonempty) :
    cap W U ∈ Set.range (fun P : RawPoint ι => orderedPrice W P.profile) := by
  obtain ⟨P,hP⟩ := realize U hu hv
  refine ⟨P,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [ordered_price_twice P h,cap_twice U h]
  simp only [hP,cost]

end CommonGeneratorThresholds.GraphSplit
