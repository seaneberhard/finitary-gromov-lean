/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Dyad
public import PowerGap.TiltMotion

/-! Quantitative continuity of both tilted moments as functions of a linear reward and a quadratic penalty. -/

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

def utility (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) (V : Rot F) :=
  L*(⟪V x,g⟫-⟪dyad (V x),M⟫)

def posterior (ν : Law F) (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) :=
  gibbs ν (utility L x g M)

def response (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  bary (posterior ν L x g M) x

def output (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  second (posterior ν L x g M) x

theorem dyad_test (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) : |⟪dyad x,M⟫| ≤ ‖M‖ := by
  exact (norm_inner_le_norm (𝕜 := ℝ) (dyad x) M).trans
    (mul_le_of_le_one_left (norm_nonneg _) (dyad_le p))

theorem utility_change (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (V : Rot F) :
    |utility L x g M V-utility L x h N V| ≤ L*(‖g-h‖+‖M-N‖) := by
  have y : ‖V x‖ ≤ 1 := (V.norm_map _).le.trans p
  have z : utility L x g M V-utility L x h N V =
      L*(⟪g-h,V x⟫-⟪dyad (V x),M-N⟫) := by
    rw [utility,utility,real_inner_comm (V x) (g-h),inner_sub_right,inner_sub_right]
    ring
  rw [z,abs_mul,abs_of_nonneg lp]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (inner_estimate _ y) (dyad_test y _))) lp

theorem response_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) (g : F) (p : ‖x‖ ≤ 1) :
    ‖response ν L x M g‖ ≤ 1 := bary_le _ p

theorem output_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) (g : F) (p : ‖x‖ ≤ 1) :
    ‖output ν L x M g‖ ≤ 1 := second_le _ p

theorem response_change (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) :
    ‖response ν L x M g-response ν L x N h‖ ≤ 4*(L*(‖g-h‖+‖M-N‖)) :=
  gibbs_lipschitz ν (utility_change lp p) (p := fun V => V x)
    (fun V => (V.norm_map _).le.trans p)

theorem output_change (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) :
    ‖output ν L x M g-output ν L x N h‖ ≤ 4*(L*(‖g-h‖+‖M-N‖)) :=
  gibbs_lipschitz ν (utility_change lp p) (p := fun V => dyad (V x))
    (fun V => dyad_le ((V.norm_map _).le.trans p))

end Sketch
end BGT.Gap.Power.Rotations
