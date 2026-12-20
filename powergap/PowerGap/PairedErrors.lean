/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewSample
public import PowerGap.MomentSizes

/-! Control both orientations at each scale and select the same word at two scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def bothErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  sumErrors L R X Z U + sumErrors L R Z X U⁻¹

def scaledErrors (t h s : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ((power t s)^2*power t h)*bothErrors (t^h) R X Z U

theorem scaledErrors_nonneg (big : 6000001 ≤ t) (h s : ℕ) :
    0 ≤ scaledErrors t h s R X Z U :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (power_pos big _).le)
    (add_nonneg (sumErrors_nonneg _ _ _ _ _) (sumErrors_nonneg _ _ _ _ _))

variable [Nontrivial E]

theorem scaledErrors_mean {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : (power t u)^2 ≤ dR E)
    (lo : squareRank (dR Q) (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (units4 J K) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (fast_expectation big dim a s x z small (power_one big _) fit)
    (fast_expectation big dim a s z x small (power_one big _) fit)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem one_atom_pair {f g : Rot E → ℝ}
    (u : ∀ x, 0 ≤ f x) (v : ∀ x, 0 ≤ g x)
    (hf : law.mean f ≤ 1/2) (hg : law.mean g ≤ 1/2) :
    ∃ a ∈ law.atoms, f a.2 ≤ 1 ∧ g a.2 ≤ 1 := by
  have z := add_le_add hf hg
  rw [← Law.mean_add] at z
  obtain ⟨a,b,h⟩ := atom_witness z
  exact ⟨a,b,by linarith only [h,v a.2],by linarith only [h,u a.2]⟩

end Sketch
end BGT.Gap.Power.Rotations
