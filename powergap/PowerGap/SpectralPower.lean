/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpectralLift

/-! Products and powers of spaces in moving coordinates, charged in the fixed coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b : I → OrthonormalBasis A ℝ E) {V : Submodule ℝ (I → ℝ)}

theorem liftRows_mono (h : V ≤ W) : liftRows b V ≤ liftRows b W :=
  fun _ u x y => h (u x y)

theorem liftRows_one (h : (1 : I → ℝ) ∈ W) :
    (1 : I → A → ℝ) ∈ liftRows b W := by
  intro x y
  simp only [Pi.one_apply,specOp_one]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp

theorem liftRows_scalar {a : I → ℝ} (h : a ∈ W) :
    (fun i _ => a i) ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (fun _ => a i) = a i • (1 : E →L[ℝ] E) := by
    apply specOp_ext
    simp
  simp_rw [e,smul_apply,real_inner_smul_left]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp [mul_comm]

variable [FiniteDimensional ℝ E]

theorem liftRows_mul : liftRows b V * liftRows b W ≤ liftRows b (V*W) := by
  refine Submodule.mul_le.mpr ?_
  intro z hz w hw x y
  let c := stdOrthonormalBasis ℝ E
  have e (i : I) :
      ⟪specOp (b i) ((z*w) i) x,y⟫ =
        ∑ j, ⟪specOp (b i) (z i) (c j),y⟫ * ⟪specOp (b i) (w i) x,c j⟫ := by
    rw [Pi.mul_apply,specOp_mul]
    change ⟪specOp (b i) (z i) (specOp (b i) (w i) x),y⟫ = _
    conv_lhs => rw [← c.sum_repr' (specOp (b i) (w i) x)]
    rw [map_sum,sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_smul_left,real_inner_comm (c j),mul_comm]
  simp_rw [e]
  let u (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (z i) (c j),y⟫
  let v (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (w i) x,c j⟫
  have h : ∑ j, u j * v j ∈ V*W :=
    Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (hz (c j) y) (hw x (c j))
  convert h using 1
  ext
  simp [Finset.sum_apply,u,v]

theorem liftRows_pow (n : ℕ) : liftRows b W ^ n ≤ liftRows b (W^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Submodule.one_le]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (liftRows_mul b)
    exact Submodule.mul_le.mpr fun _ f _ g => Submodule.mul_mem_mul (ih f) g

end Sketch
end BGT.Gap.Power.Rotations
