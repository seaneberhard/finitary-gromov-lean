/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TestMargins

/-! A test survives any future rotation moving its direction by the remaining budget. The final net can therefore be fixed at the outset. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

def Pass (t : ℕ) (L : F →ₗᵢ[ℝ] E) (x : F) (H Z : Rot E) :=
  testBias t / 4 ≤ ⟪(Z*H) (L x),L x⟫

def Kept (t : ℕ) (L : F →ₗᵢ[ℝ] E) (x : F) (V : Rot E) :=
  testBias t / 3 ≤ ⟪V (L x),L x⟫

def Respects (t : ℕ) (L : F →ₗᵢ[ℝ] E) (v : Fin m → F) (Y : Rot E) :=
  ∀ i, ‖Y (L (v i))-L (v i)‖ ≤ ((testCount t - m:ℕ):ℝ)*testError t

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Respects.prev (p : m < testCount t) (v : Fin m → F)
    (e : ∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t)
    (h : Respects t L (Fin.cons x v) Y) : Respects t L v (Y*U⁻¹) := by
  intro i
  have z := h i.succ
  rw [Fin.cons_succ] at z
  change ‖Y ((U⁻¹ : Rot E) (L (v i))) - L (v i)‖ ≤ _
  rw [show testCount t-m = 1+(testCount t-(m+1)) by omega,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (L (v i))) _).trans (add_le_add ?_ z)
  rw [← map_sub,Y.norm_map,← U.norm_map,map_sub]
  change ‖U (U.symm (L (v i)))-U (L (v i))‖ ≤ _
  rw [U.apply_symm_apply,norm_sub_rev]
  exact e i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem kept_near (e : Kept t L x V) (p : ‖x‖ = 1)
    (h : ‖(Z*H) (L x)-V (L x)‖ ≤ testBias t/12) : Pass t L x H Z := by
  have a := norm_inner_le_norm (𝕜 := ℝ) ((Z*H) (L x)-V (L x)) (L x)
  rw [L.norm_map,p,mul_one,inner_sub_left,Real.norm_eq_abs] at a
  unfold Kept at e
  unfold Pass
  linarith only [e,(abs_le.mp (a.trans h)).1]

omit [FiniteDimensional ℝ F] in
theorem survives [Nontrivial E] (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^300000)
    (e : Kept t L x V) (p : ‖x‖ = 1)
    (h : ‖Y (L x)-L x‖ ≤ testBias t/24)
    (near : separation (V*Y*H⁻¹) Z ≤ resolution t (j+1)) : Pass t L x H Z := by
  apply kept_near e p
  have dim : dR E ≤ power t 300000 := by unfold dR power; exact_mod_cast d
  have b := (op_le_separation _ _).trans
    ((mul_le_mul_of_nonneg_left near (Real.sqrt_nonneg _)).trans
      (tests_net big (dR_nonneg E) dim j))
  have g := (op (V*Y*H⁻¹)-op Z).le_opNorm (H (L x))
  rw [H.norm_map,L.norm_map,p,mul_one,sub_apply] at g
  change ‖(V*Y*H⁻¹) (H (L x)) - (Z*H) (L x)‖ ≤ _ at g
  have w : (V*Y*H⁻¹) (H (L x)) = V (Y (L x)) := by
    change ((V*Y*H⁻¹)*H) (L x) = _
    rw [inv_mul_cancel_right]
    rfl
  rw [w,norm_sub_rev] at g
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (Y (L x))) _).trans ?_
  rw [← map_sub V,V.norm_map]
  linarith only [g,b,h]

end Sketch
end BGT.Gap.Power.Rotations
