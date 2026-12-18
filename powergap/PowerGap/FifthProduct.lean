/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarticTest

/-! Control a fifth power using a common approximate eigenvector for five positive partial sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem fifth_step {T : E →L[ℝ] E} {y : E} {b : ℝ} (cp : 0 ≤ c)
    (bp : 0 ≤ b) (bc : b ≤ c) (h : ‖T‖ ≤ c) (one : ‖T x-b • x‖ ≤ c/10^9)
    {k : ℕ} (v : ‖y-b^k • x‖ ≤ k*c^k/10^9) :
    ‖T y-b^(k+1) • x‖ ≤ (↑(k+1:ℕ):ℝ)*c^(k+1)/10^9 := by
  rw [show T y-b^(k+1) • x = T (y-b^k • x)+b^k • (T x-b • x) by
    rw [map_sub,map_smul,smul_sub,smul_smul,pow_succ]; abel]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((T.le_opNorm _).trans
    (mul_le_mul h v (norm_nonneg _) cp)) (show _ ≤ c^k*(c/10^9) from ?_)) ?_)
  · rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _)]
    exact mul_le_mul (pow_le_pow_left₀ bp bc k) one (norm_nonneg _) (pow_nonneg cp _)
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem fifth_product {W X Y Z V : E →L[ℝ] E} {b : ℝ} (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (lo : c ≤ 25*b) (bc : b ≤ c)
    (w : ‖W‖ ≤ c) (u : ‖X‖ ≤ c) (y : ‖Y‖ ≤ c) (z : ‖Z‖ ≤ c) (v : ‖V‖ ≤ c)
    (aw : ‖W x-b • x‖ ≤ c/10^9) (ax : ‖X x-b • x‖ ≤ c/10^9)
    (ay : ‖Y x-b • x‖ ≤ c/10^9) (az : ‖Z x-b • x‖ ≤ c/10^9)
    (av : ‖V x-b • x‖ ≤ c/10^9) :
    c^5 ≤ 10^8*‖W*(X*(Y*(Z*V)))‖ := by
  have bp : 0 ≤ b := by linarith only [lo,cp]
  have o := fifth_step (k := 0) (y := x) cp bp bc v av (by simp)
  have a := fifth_step cp bp bc z az o
  have e := fifth_step cp bp bc y ay a
  have d := fifth_step cp bp bc u ax e
  have g := fifth_step cp bp bc w aw d
  have f := (norm_le_norm_sub_add (b^5 • x) (W (X (Y (Z (V x)))))).trans
    (add_le_add (by rw [norm_sub_rev]) ((W*(X*(Y*(Z*V)))).le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg bp _),n] at f
  norm_num at f g
  linarith only [f,g,pow_le_pow_left₀ cp lo 5,pow_nonneg cp 5]

end Sketch
end BGT.Gap.Power.Rotations
