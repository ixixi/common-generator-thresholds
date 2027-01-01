module

public import CommonGeneratorThresholds.RawWireTriangle
public import OAI.LinearAlgebra.MatrixExponent.Rectangle.Support

@[expose] public section

noncomputable section
namespace CommonGeneratorThresholds
open OAI.LinearAlgebra.MatrixExponent

variable {a b c : ℝ}

/-- On nonnegative shapes the supremum over array functionals equals the
arithmetic exponent. The maximizing homomorphism comes from the same field. -/
theorem raw_triangle_exponent (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    rawTriangle a b c = Rectangle.exponent ℚ a b c := by
  rw [rawTriangle,raw_wire_range]
  change sSup ((fun f : Rectangle.Point ℚ => Rectangle.score f a b c) ''
    {f | Monotone f}) = _
  apply IsGreatest.csSup_eq
  have hs := Rectangle.support ℚ
  constructor
  · obtain ⟨x,y,z,hp,he⟩ := hs.attains ha hb hc
    obtain ⟨f,hf,hsf⟩ := hp.score (a:=a) (b:=b) (c:=c)
    exact ⟨f,hf,hsf.symm.trans he⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨x,y,z,hp,he⟩ :=
    Rectangle.score_eq_load (f:=f) (a:=a) (b:=b) (c:=c) hf
  exact he.symm.trans_le (hs.bound ha hb hc hp)

end CommonGeneratorThresholds
