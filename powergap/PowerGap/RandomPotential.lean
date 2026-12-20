/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClippedReward

/-! The untruncated log partition function has unit Lipschitz constant and the conditional first moment is a subgradient at every point. -/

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

def potential (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  logSum ν (utility L x g M) / L

theorem potential_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    |potential ν L x M g-potential ν L x M h| ≤ ‖g-h‖ := by
  rw [potential,potential,← sub_div,abs_div,abs_of_pos lp,div_le_iff₀ lp,mul_comm]
  simpa only [sub_self,norm_zero,add_zero] using logSum_move ν
    (utility_change (M := M) (N := M) (g := g) (h := h) lp.le p)

theorem potential_cont (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (potential ν L x M) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_norm_sub_le.mpr
  simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using potential_move ν lp p M

theorem potential_plane (ν : Law F) (lp : 0 < L) (x : F) (M : F ⊗[ℝ] F) (g h : F) :
    ⟪response ν L x M g,h-g⟫ ≤ potential ν L x M h-potential ν L x M g := by
  rw [potential,potential,← sub_div,le_div_iff₀ lp,mul_comm,inner_sub_right]
  refine le_trans ?_ (logSum_tangent ν (utility L x g M) (utility L x h M))
  rw [mean_sub,utility_mean,utility_mean]
  unfold response posterior
  exact le_of_eq (by ring)

theorem potential_integrable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Integrable (potential ν L x M) (stdGaussian F) := by
  let c := potential ν L x M 0
  have e : Integrable (fun g : F => ‖g‖ + |c|) (stdGaussian F) :=
    IsGaussian.integrable_id.norm.add (integrable_const _)
  refine e.mono' (potential_cont ν lp p M).aestronglyMeasurable (.of_forall fun g => ?_)
  have l := potential_move ν lp p M g 0
  rw [sub_zero] at l
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans l)

end Sketch
end BGT.Gap.Power.Rotations
