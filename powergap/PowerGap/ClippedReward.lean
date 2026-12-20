/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.UtilityOrder

/-! Truncate the Gaussian reward to a fixed ball before tilting. This makes the required near-invariance estimates uniform, including at large inputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

def reward (L : ℝ) (g : F) := L • radial L g

theorem reward_norm (lp : 0 < L) (g : F) : ‖reward L g‖ ≤ L := by
  rw [reward,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_of_le_one_right lp.le (radial_small lp g)

theorem reward_le (lp : 0 < L) (g : F) : ‖reward L g‖ ≤ ‖g‖ := by
  rw [reward,norm_smul,Real.norm_of_nonneg lp.le,radial_norm lp,← mul_div_assoc,
    div_le_iff₀ (radial_pos lp g),mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

theorem reward_eq (lp : 0 < L) (h : ‖g‖ ≤ L) : reward L g = g := by
  rw [reward,radial,max_eq_left h,smul_inv_smul₀ lp.ne']

theorem reward_move (lp : 0 < L) (g h : F) : ‖reward L g-reward L h‖ ≤ 2*‖g-h‖ := by
  rw [reward,reward,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le]
  exact radial_move lp g h

theorem reward_rot (L : ℝ) (V : Rot F) (g : F) : reward L (V g) = V (reward L g) := by
  rw [reward,reward,radial_rot,map_smul]

theorem reward_cont (lp : 0 < L) : Continuous (reward (F := F) L) :=
  continuous_const.smul (radial_cont lp)

theorem response_move (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    ‖response ν L x M g-response ν L x M h‖ ≤ 4*L*‖g-h‖ := by
  simpa only [sub_self,norm_zero,add_zero,mul_assoc] using
    response_change (M := M) (N := M) (g := g) (h := h) ν lp p

theorem response_cont (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (response ν L x M) :=
  (lipschitzWith_iff_norm_sub_le (C := ⟨4*L,by positivity⟩) |>.mpr
    (response_move ν lp p M)).continuous

theorem output_cont (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (output ν L x M) := by
  apply LipschitzWith.continuous (K := ⟨4*L,by positivity⟩)
  refine (lipschitzWith_iff_norm_sub_le (f := output ν L x M) (C := ⟨4*L,by positivity⟩)).mpr ?_
  intro g h
  change ‖output ν L x M g-output ν L x M h‖ ≤ 4*L*‖g-h‖
  simpa only [sub_self,norm_zero,add_zero,mul_assoc] using
    output_change (M := M) (N := M) (g := g) (h := h) ν lp p

def fieldAt (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) := response ν L x M ∘ reward L

def matrixAt (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) := output ν L x M ∘ reward L

theorem field_fit (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    FitsOrbit ν x (fieldAt ν L x M) :=
  ⟨(response_cont ν lp.le p M).comp (reward_cont lp),
    fun g => ⟨posterior ν L x (reward L g) M,Subset.rfl,rfl⟩⟩

theorem field_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    ‖fieldAt ν L x M g-fieldAt ν L x M h‖ ≤ 8*L*‖g-h‖ := by
  refine (response_move ν lp.le p M _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (reward_move lp g h) lp.le]

end Sketch
end BGT.Gap.Power.Rotations
