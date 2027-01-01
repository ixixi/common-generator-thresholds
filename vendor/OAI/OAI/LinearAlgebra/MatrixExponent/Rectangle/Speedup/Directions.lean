-- Modified for CGT on 2026-12-30 to use the Lean 4.35 module system.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # The one-sided coordinate derivatives of an exponent -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Set

def vary (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) (t : ℝ) : ℝ :=
  ![L (a + t) b c, L a (b + t) c, L a b (c + t)] e

def partialRight (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) : ℝ :=
  derivWithin (vary L a b c e) (Ici 0) 0

end OAI.LinearAlgebra.MatrixExponent.Rectangle
