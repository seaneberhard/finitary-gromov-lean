/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AngleSpread

/-! Every proposed center misses a fixed fraction of the real eigenvalues, except in the near-scalar case. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable [Nontrivial E] {u : ℝ}

theorem angles_apart (p : ScalarList J K) (pos : 0 < u)
    (tr : u ≤ |tau (op V)|) (low : bias J V ≤ 1/100)
    (square : bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ u^2/4) (c : ℝ) :
    finrank ℝ E < 512*(univ.filter fun i => u/100 ≤ |angleValues V i-c|).card := by
  let v := √((1+tau (op (V*V)))/2)
  have e := cosine_second V
  have f : v^2 = (1+tau (op (V*V)))/2 := Real.sq_sqrt ((sq_nonneg _).trans e)
  have y : u ≤ v := tr.trans (le_of_sq_le_sq (e.trans_eq f.symm) (Real.sqrt_nonneg _))
  have h := mixed_peak (rotTrace_bound p (V*V)) pos y f square
  have : NeZero (finrank ℝ E) := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  refine (Fintype.card_fin _).symm.trans_lt (many_distances (angleValues V) (pos.trans_le y) ?_ (u/100) c
    (by positivity) (by linarith) ?_)
  swap
  · rw [Fintype.card_fin]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (dR_nonneg E)) (cosine_mixed_lower p V c)
    exact sub_le_sub h (mul_le_mul_of_nonneg_left low (abs_nonneg _) |>.trans_eq (by ring))
  · rw [Fintype.card_fin,cosine_square_mean,f]
    exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations
