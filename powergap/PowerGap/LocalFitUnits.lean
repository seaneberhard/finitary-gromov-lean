/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitLength

/-! Elementary dyadic comparisons for the four displacement scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

def wordEps (A : ℕ) : ℝ := ((2:ℝ)^A)⁻¹

theorem wordEps_pos (A : ℕ) : 0 < wordEps A := by unfold wordEps;positivity

theorem wordEps_mono (le : A ≤ L) : wordEps L ≤ wordEps A := by
  unfold wordEps
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)

theorem wordEps_mul (w : p ≤ 2^A) (le : A+k ≤ L) :
    (p:ℝ)*wordEps L ≤ wordEps k := by
  rw [wordEps,wordEps,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^k) w).trans
    ((pow_add (2:ℕ) A k).symm.trans_le (Nat.pow_le_pow_right (by decide) le))

theorem wordEps_dbl (x : 0 < A) (w : 2*m ≤ 2^A) :
    wordEps (101*A) + 2*(m:ℝ)*wordEps (102*A) ≤ wordEps (100*A) := by
  have a := wordEps_mul w (by omega : A+101*A ≤ 102*A)
  push_cast at a
  refine (add_le_add le_rfl a).trans ?_
  rw [← two_mul]
  exact_mod_cast wordEps_mul (by decide : 2 ≤ (2:ℕ)^1) (by omega : 1+100*A ≤ 101*A)

theorem wordEps_fit (x : 0 < A) (pp : 0 < p) (w : p ≤ 2^A) :
    (p:ℝ)*wordEps (104*A) ≤ wordEps (102*A) ∧ wordEps (104*A) ≤ 1/2000 ∧
      wordEps (100*A) ≤ ((p:ℝ)^100)⁻¹ := by
  refine ⟨wordEps_mul w (by omega),?_,?_⟩
  · exact (wordEps_mono (by omega : 11 ≤ 104*A)).trans (by norm_num [wordEps])
  unfold wordEps
  rw [mul_comm,pow_mul]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.pow_le_pow_left w 100

end Sketch
end BGT.Gap.Power.Rotations
