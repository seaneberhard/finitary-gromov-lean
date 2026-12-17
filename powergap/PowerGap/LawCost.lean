/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShortLaw

/-! Linear dependence on the reciprocal invariance error with explicit dependence on dimension, precision and the residual test term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {j l a q : ℕ} {ε ρ : ℝ}

theorem law_room (p : 0 < ε) (fit : 1 ≤ (j:ℝ)*ε) (len : j*(l+a+1) ≤ q) :
    ε*((2^l:ℕ):ℝ) ≤ (ε*((2:ℝ)^a)⁻¹)*((1+ε)^q-1) := by
  have x : 2 ≤ (1+ε)^j :=
    (by linarith : 2 ≤ 1+(j:ℝ)*ε).trans (one_add_mul_le_pow (by linarith) j)
  have y : (2:ℝ)^(l+a+1) ≤ (1+ε)^q := by
    refine (pow_le_pow_left₀ (by norm_num) x _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) len
  have z : (2:ℝ)^(l+a) ≤ (1+ε)^q-1 := by
    rw [pow_succ] at y
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := l+a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity))
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact le_of_eq (by field_simp)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem count_marks (p : 0 < ρ) (box : 2+ρ ≤ 2^l * ρ)
    (s : Finset (Mark E)) (sep : Apart s mdist ρ) :
    s.card ≤ 2^(l*(finrank ℝ E)^2) := by
  have h := ball_count s (fun i => op i.2) (by positivity : 0 < ρ/2)
    (by linarith : 1+ρ/2 ≤ 2^l * (ρ/2)) (fun _ _ => norm_op _)
    (fun i hi j hj ne => (by linarith : ρ/2+ρ/2 ≤ ρ).trans (sep i hi j hj ne).le)
  rwa [BGT.Walks.end_dim] at h

theorem short_law [DecidableEq (Rot E)] (A : Finset (Rot E))
    (p : 0 < ε) (rp : 0 < ρ) (box : 2+ρ ≤ 2^l*ρ)
    (fit : 1 ≤ (j:ℝ)*ε) (len : j*(l*(finrank ℝ E)^2+a+1) ≤ q) :
    ∃ law : Law E, law.Short A q ∧ law.Compares A ρ ε (ε*((2:ℝ)^a)⁻¹) := by
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,Nat.cast_zero,zero_mul] at fit
    norm_num at fit
  exact average_words A (lt_of_lt_of_le (by positivity) len) p rp.le (by positivity)
    (law_room p fit len) (count_marks rp box)

end BGT.Gap.Power.Rotations
