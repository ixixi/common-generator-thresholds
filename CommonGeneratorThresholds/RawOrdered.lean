module

public import CommonGeneratorThresholds.RawWireExponent
public import OAI.LinearAlgebra.MatrixExponent.FieldFormula

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.MatrixExponent

variable {a b c : ℝ}

/-- Ordered weights, with the zero side separated before the positive formula. -/
theorem raw_ordered (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    rawTriangle a b c = if c = 0 then a+b else
      a+b+(max ((a+b)*c-a*b) 0)^2/(4*a*b*c) := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  rw [raw_triangle_exponent ha hb hc,Rectangle.exponent_eq ℚ ha hb hc,
    Rectangle.U,ite_eq_left (le_min (hcb.trans hba) hcb),Rectangle.benchmark]
  split
  · rename_i h; simp [h]
  rfl

end CommonGeneratorThresholds
