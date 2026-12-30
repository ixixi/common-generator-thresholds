module

public import CommonGeneratorThresholds.Kruskal

@[expose] public section
noncomputable section
namespace CommonGeneratorThresholds
open InvariantTensorRank Tensor
open scoped Classical

theorem triangle_strict (Z : SpectralInput) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxz : z ≤ x) (hyz : z ≤ y)
    (h : x*y < (x+y)*z) :
    Z.psi x y z = (x*y+x*z+y*z)^2 / (4*x*y*z) := by
  rw [Z.triangle_value _ _ _ hz.le hxz hyz, max_eq_left (by linarith)]
  field_simp
  ring

theorem triangle_strict_symmetric (Z : SpectralInput) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x*y < (x+y)*z) (hyz : y*z < (y+z)*x) (hzx : z*x < (z+x)*y) :
    Z.psi x y z = (x*y+x*z+y*z)^2 / (4*x*y*z) := by
  rcases le_total x y with h|h
  · rcases le_total z x with hz'|hz'
    · exact triangle_strict Z hx hy hz hz' (hz'.trans h) hxy
    rw [Z.rotate x y z hx.le hy.le hz.le,triangle_strict Z hy hz hx h hz' hyz]
    ring
  rcases le_total z y with hz'|hz'
  · exact triangle_strict Z hx hy hz (hz'.trans h) hz' hxy
  rw [Z.rotate x y z hx.le hy.le hz.le,Z.rotate y z x hy.le hz.le hx.le,
    triangle_strict Z hz hx hy hz' h hzx]
  ring

/-- The rectangular numerical application requires no additional input
once the general spectral facts are used. -/
theorem spectral_to_rectangular (Z : SpectralInput) : RectangularInput := by
  intro a b c ha hb hc hab hbc hac
  rw [← omega_fixed,spectral_rectangular Z,triangle_strict_symmetric Z
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hac) (by rw [mul_comm,add_comm]; exact_mod_cast hbc)
    (by rw [mul_comm,add_comm]; exact_mod_cast hab)]
  ring

theorem spectral_binary {I : Bool → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    (Z : SpectralInput) (hd : ∀ i, Fintype.card (I i) = 2) :
    Phi I (s := 1) (by norm_num) = 9/4 ∧ Phi I (s := 2) (by norm_num) = 25/8 :=
  binary_values (spectral_to_rectangular Z) hd

end CommonGeneratorThresholds
