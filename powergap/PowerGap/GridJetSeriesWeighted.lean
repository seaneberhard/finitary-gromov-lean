/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopUnif

/-! Cost of the truncated series with trace dimensions charged separately in each product. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

open Growth.ScalarGrid.Traces (Expression Slot charge)

def weighted (m : ℝ) (f : Expression) := f.weight m * 2^f.degree

variable {V W Y : R} {tr : R →+ ℂ} {m : ℝ}

theorem weighted_mono (h : 1 ≤ m) (f : Expression) {d : ℕ} (b : f.degree ≤ d) :
    weighted m f ≤ f.weight m * 2^d :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) b)
    (f.weight_nonneg (zero_le_one.trans h))

theorem Admissible.weighted_fee [NormOneClass R] (h : Admissible tr V W Y m r)
    (J : ℕ) (f : Expression) :
    fee J r (coefficients J tr V W f) (evaluate tr V Y f) ≤ weighted m f := by
  induction f with
  | one =>
    simp only [coefficients,evaluate,fee_constant,norm_one,weighted,Expression.weight,
      Expression.degree,pow_zero,mul_one,le_refl]
  | add f g a b =>
    rw [coefficients,evaluate]
    apply (fee_add J h.scale _ _ _ _).trans
    have u := a.trans (weighted_mono h.size f (le_max_left _ g.degree))
    have v := b.trans (weighted_mono h.size g (le_max_right f.degree _))
    apply (add_le_add u v).trans
    rw [weighted,Expression.weight,Expression.degree,add_mul]
  | scale c f a =>
    rw [coefficients,evaluate]
    apply (fee_scale J h.scale _ _ _).trans
    apply (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans
    simp only [weighted,Expression.weight,Expression.degree,mul_assoc,le_refl]
  | attach s f a =>
    rw [coefficients,evaluate]
    have p := zero_le_one.trans h.size
    have q : 0 ≤ weighted m f := mul_nonneg (f.weight_nonneg p) (by positivity)
    apply (fee_product J h.scale _ _ _ _).trans
    apply (mul_le_mul a (h.entry_fee J s) (fee_pos J h.scale _ _) q).trans
    simp only [weighted,Expression.weight,Expression.degree,pow_add]
    exact le_of_eq (by ring)

end Growth.ScalarGrid.Truncation

end

/-! Truncation bounds using weighted sums of expressions. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

open Growth.ScalarGrid.Traces (Expression Slot charge)

variable [NormOneClass R] {V W Y : R} {tr : R →+ ℂ} {m δ : ℝ}

theorem weighted_general (J : ℕ) (f : Expression)
    (mp : 1 ≤ m) (a : ‖V‖ ≤ 1) (b : ‖W‖ ≤ 1)
    (q : ‖1-V*W‖ ≤ 1) (t : ∀ x, ‖tr x‖ ≤ m * ‖x‖) :
    ‖approximate J tr V W f‖ ≤ 2^J * weighted m f := by
  have h : Admissible tr V W 0 m (1/2) :=
    ⟨by norm_num,mp,a,b,fun z => (by norm_num at z),by linarith only [q],t⟩
  exact (discounted J _ _).trans
    (mul_le_mul_of_nonneg_left (h.weighted_fee J f) (by positivity))

theorem weighted_near (J : ℕ) (f : Expression)
    (mp : 1 ≤ m) (a : ‖V‖ ≤ 1) (b : ‖W‖ ≤ 1) (e : Y*V = 1)
    (dp : 0 < δ) (du : δ ≤ 1/2) (q : ‖1-V*W‖ ≤ δ) (t : ∀ x, ‖tr x‖ ≤ m * ‖x‖) :
    ‖evaluate tr V Y f - approximate J tr V W f‖ ≤ weighted m f * (2*δ)^(J+1) := by
  have u : 1 ≤ (2*δ)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [du]
  have h : Admissible tr V W Y m (2*δ)⁻¹ := by
    refine ⟨by positivity,mp,a,b,fun _ => e,?_,t⟩
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [q]
  have w := remainder J (coefficients J tr V W f) (evaluate tr V Y f) u
  rw [inv_inv] at w
  exact w.trans (mul_le_mul_of_nonneg_right (h.weighted_fee J f) (by positivity))

end Growth.ScalarGrid.Truncation

end
