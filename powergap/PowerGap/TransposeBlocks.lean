/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlippedNorm

/-! Partial transpose costs at most the dimension in operator norm. Use a coordinate test so no tensor norm comparison is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

def place (f : X → ℝ) (u : E) : Rows X E := WithLp.toLp 2 fun x => f x • u

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem place_apply (f : X → ℝ) (u : E) (x : X) : place f u x = f x • u := rfl

def coord (b : OrthonormalBasis D ℝ E) (F : Rows X E) (i : D) (x : X) := ⟪b i,F x⟫

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem place_expand (b : OrthonormalBasis D ℝ E) (f : Rows X E) :
    (∑ i, place (coord b f i) (b i)) = f := by
  ext x
  simp only [WithLp.ofLp_sum,Finset.sum_apply,place_apply,coord,b.sum_repr']

omit [FiniteDimensional ℝ E] in
theorem place_energy (b : OrthonormalBasis D ℝ E) (f : Rows X E) (j : D) :
    ∑ i, ‖place (coord b f i) (b j)‖^2 = ‖f‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,place_apply,coord,norm_smul,b.orthonormal.1,
    mul_one,Real.norm_eq_abs,sq_abs]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => b.sum_sq_inner_right _

def Reverses (A B : Rows X E →L[ℝ] Rows X E) : Prop :=
  ∀ (f g : X → ℝ) (u w : E), ⟪A (place f u),place g w⟫ = ⟪B (place f w),place g u⟫

omit [FiniteDimensional ℝ E] in
theorem Reverses.bound (b : OrthonormalBasis D ℝ E)
    {A B : Rows X E →L[ℝ] Rows X E} (h : Reverses A B) :
    ‖A‖ ≤ (Fintype.card D:ℝ)*‖B‖ := by
  refine bilinear_cap _ (by positivity) fun f g => ?_
  have pair (x y : Rows X E) : 2*⟪B x,y⟫ ≤ ‖B‖*(‖x‖^2+‖y‖^2) := by
    have z := (real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
    linarith only [z,mul_nonneg (norm_nonneg B) (sq_nonneg (‖x‖-‖y‖))]
  conv_lhs => rw [← place_expand b f,← place_expand b g]
  simp only [map_sum,sum_inner,inner_sum,h _ _ _ _,mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pair _ _).trans ?_
  simp only [mul_add,sum_add_distrib,← mul_sum]
  have a : ∑ i, ∑ j, ‖place (coord b g i) (b j)‖^2 = (Fintype.card D:ℝ)*‖g‖^2 := by
    rw [sum_comm]; simp only [place_energy,sum_const,card_univ,nsmul_eq_mul]
  rw [a]
  simp only [place_energy,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
