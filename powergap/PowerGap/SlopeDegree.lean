/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CosineDegree
public import PowerGap.SlopeBound

/-! The divided difference acts in two slots. Multiplication by the first variable and the degree bound on the second give total degree at most q minus one. -/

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

theorem slope_entry_rec (b : OrthonormalBasis A ℝ E) (z : A → ℝ) (v : ℝ)
    (k : ℕ) (x y : E) :
    ⟪specOp b (fun l => turnSlope (k+2) v (z l)) x,y⟫ =
    2*v*⟪specOp b (fun l => turnSlope (k+1) v (z l)) x,y⟫ -
      ⟪specOp b (fun l => turnSlope k v (z l)) x,y⟫ +
      2*⟪specOp b (fun l => turnCos (k+1) (z l)) x,y⟫ := by
  have e : specOp b (fun l => turnSlope (k+2) v (z l)) =
      (2*v) • specOp b (fun l => turnSlope (k+1) v (z l)) -
      specOp b (fun l => turnSlope k v (z l)) +
      (2:ℝ) • specOp b (fun l => turnCos (k+1) (z l)) := by
    apply specOp_ext
    intro i
    simp only [add_apply,sub_apply,smul_apply,specOp_apply,turnSlope,smul_smul,
      sub_smul,add_smul]
  rw [e,add_apply,sub_apply,smul_apply,smul_apply,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]

theorem turnSlope_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (k : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => turnSlope k (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(k-1)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [turnSlope,specOp]
    exact Submodule.zero_mem _
  | one =>
    have e (i : I) (j : A) :
        specOp (b i) (fun l => turnSlope 1 (z i j) (z i l)) = 1 :=
      specOp_one
    simp_rw [e]
    have q := liftRows_one b (Submodule.one_le.mp le_rfl :
      (1 : I → ℝ) ∈ (1 : Submodule ℝ (I → ℝ)))
    rw [Nat.sub_self,pow_zero]
    convert (liftRows b 1).smul_mem ⟪x,y⟫ q using 1
    ext
    simp
  | more k u v =>
    rw [Nat.add_sub_cancel] at v
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k-1 ≤ k+1 by omega)) u
    have h := liftRows_scalar b ((turnCos_degree b unit z p (k+1)) x y)
    let V := liftRows b (W^(k+1))
    have w := V.add_mem (V.sub_mem (V.smul_mem (2:ℝ) q) r) (V.smul_mem (2:ℝ) h)
    rw [show k+2-1=k+1 by omega]
    convert w using 1
    ext i j
    simp only [slope_entry_rec,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
