/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesCost

/-! A common weighted bound for small defects and for general contractions. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

variable [NormOneClass R] {V W Y : R}

theorem fee_inverse (J : ℕ) (p : 0 ≤ r) (h : 1 ≤ r → Y*V = 1)
    (w : ‖W‖ ≤ 1) (q : ‖1-V*W‖*r ≤ 1/2) :
    fee J r (inverseTerms V W) Y ≤ 2 := by
  apply le_trans _ (half_cost J).le
  apply add_le_add (inverse_low J p w q)
  rw [high]
  split
  · rename_i u
    have m := (le_mul_of_one_le_right (norm_nonneg _) u).trans q
    rw [inverse_remainder (h u)]
    have a := (norm_mul_le Y ((1-V*W)^(J+1))).trans
      (mul_le_mul (inverse_short (h u) w m) (norm_pow_le _ _) (norm_nonneg _) (by norm_num))
    apply (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ r^(J+1))).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q _) (by norm_num)
  · rw [mul_zero]
    positivity

omit [NormOneClass R] in
theorem discounted (J : ℕ) (a : ℕ → R) (x : R) :
    ‖take J a‖ ≤ 2^J * fee J (1/2) a x := by
  rw [fee,high,ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 1/2),mul_zero,add_zero,low,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have e := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [one_div,inv_pow,mul_left_comm]
  apply le_mul_of_one_le_right (norm_nonneg _)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) e

omit [NormOneClass R] in
theorem remainder (J : ℕ) (a : ℕ → R) (x : R) (u : 1 ≤ r) :
    ‖x-take J a‖ ≤ fee J r a x * (r⁻¹)^(J+1) := by
  have p : 0 < r := by linarith only [u]
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),fee,high,ite_eq_left u]
  exact le_add_of_nonneg_left (low_pos J p.le a)

end Growth.ScalarGrid.Truncation

end

/-! Evaluating one product of direct and reciprocal powers inside a trace. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

open Growth.ScalarGrid.Traces (Expression Slot charge)

def entry (J : ℕ) (V W : R) (a : Slot) :=
  convolution J (seriesPow J (pin 0 V) a.1) (seriesPow J (inverseTerms V W) a.2)

def evaluate (tr : R →+ ℂ) (V Y : R) : Expression → ℂ
  | .one => 1
  | .add f g => evaluate tr V Y f + evaluate tr V Y g
  | .scale c f => c * evaluate tr V Y f
  | .attach a f => evaluate tr V Y f * tr (V^a.1 * Y^a.2)

def coefficients (J : ℕ) (tr : R →+ ℂ) (V W : R) : Expression → ℕ → ℂ
  | .one => pin 0 1
  | .add f g => coefficients J tr V W f + coefficients J tr V W g
  | .scale c f => fun h => c * coefficients J tr V W f h
  | .attach a f => convolution J (coefficients J tr V W f) (fun h => tr (entry J V W a h))

variable {V W Y : R} {tr : R →+ ℂ} {m : ℝ}

structure Admissible (tr : R →+ ℂ) (V W Y : R) (m r : ℝ) : Prop where
  scale : 0 ≤ r
  size : 1 ≤ m
  direct : ‖V‖ ≤ 1
  back : ‖W‖ ≤ 1
  inverse : 1 ≤ r → Y*V = 1
  defect : ‖1-V*W‖ * r ≤ 1/2
  bound : ∀ x : R, ‖tr x‖ ≤ m * ‖x‖

theorem Admissible.entry_fee [NormOneClass R] (h : Admissible tr V W Y m r) (J : ℕ) (a : Slot) :
    fee J r (fun j => tr (entry J V W a j)) (tr (V^a.1 * Y^a.2)) ≤ m * 2^charge a := by
  have u := fee_pow J h.scale (pin 0 V) V a.1
  rw [fee_constant] at u
  have v := fee_pow J h.scale (inverseTerms V W) Y a.2
  have e := fee_inverse J h.scale h.inverse h.back h.defect
  apply (fee_map J h.scale tr h.bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.size)
  unfold entry
  apply (fee_product J h.scale _ _ _ _).trans
  rw [charge,pow_add]
  exact mul_le_mul (u.trans (pow_le_pow_left₀ (norm_nonneg _) (h.direct.trans (by norm_num)) _))
    (v.trans (pow_le_pow_left₀ (fee_pos J h.scale _ _) e _))
    (fee_pos J h.scale _ _) (by positivity)

end Growth.ScalarGrid.Truncation

end

/-! One bound for every finite trace expression after truncating the total inverse index. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

open Growth.ScalarGrid.Traces (Expression Slot charge)

def estimate (m : ℝ) (f : Expression) := f.mass * m^f.factors * 2^f.degree

variable {V W Y : R} {tr : R →+ ℂ} {m : ℝ}

theorem estimate_mono (h : 1 ≤ m) (f : Expression) {n d : ℕ}
    (a : f.factors ≤ n) (b : f.degree ≤ d) :
    estimate m f ≤ f.mass * m^n * 2^d := by
  have p : 0 ≤ m := zero_le_one.trans h
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h a) f.mass_nonneg)
    (pow_le_pow_right₀ (by norm_num) b) (by positivity)
    (mul_nonneg f.mass_nonneg (by positivity))

theorem Admissible.expression_fee [NormOneClass R] (h : Admissible tr V W Y m r)
    (J : ℕ) (f : Expression) :
    fee J r (coefficients J tr V W f) (evaluate tr V Y f) ≤ estimate m f := by
  induction f with
  | one =>
    simp only [coefficients,evaluate,fee_constant,norm_one,estimate,Expression.mass,
      Expression.degree,Expression.factors,pow_zero,mul_one,le_refl]
  | add f g a b =>
    rw [coefficients,evaluate]
    apply (fee_add J h.scale _ _ _ _).trans
    have u := a.trans (estimate_mono h.size f (le_max_left _ g.factors)
      (le_max_left _ g.degree))
    have v := b.trans (estimate_mono h.size g (le_max_right f.factors _)
      (le_max_right f.degree _))
    apply (add_le_add u v).trans
    rw [estimate,Expression.mass,Expression.factors,Expression.degree,add_mul,add_mul]
  | scale c f a =>
    rw [coefficients,evaluate]
    apply (fee_scale J h.scale _ _ _).trans
    apply (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans
    simp only [estimate,Expression.mass,Expression.degree,Expression.factors,mul_assoc,le_refl]
  | attach s f a =>
    rw [coefficients,evaluate]
    have p := zero_le_one.trans h.size
    have q : 0 ≤ estimate m f :=
      mul_nonneg (mul_nonneg f.mass_nonneg (by positivity)) (by positivity)
    apply (fee_product J h.scale _ _ _ _).trans
    apply (mul_le_mul a (h.entry_fee J s) (fee_pos J h.scale _ _) q).trans
    simp only [estimate,Expression.mass,Expression.factors,Expression.degree,pow_succ,pow_add]
    exact le_of_eq (by ring)

end Growth.ScalarGrid.Truncation

end

/-! Uniform bounds and the order of approximation for the truncated inverse series. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Truncation

variable {R : Type} [NormedRing R] {J : ℕ} {r : ℝ}

open Growth.ScalarGrid.Traces (Expression Slot charge)

def approximate (J : ℕ) (tr : R →+ ℂ) (V W : R) (f : Expression) :=
  take J (coefficients J tr V W f)

variable [NormOneClass R] {V W Y : R} {tr : R →+ ℂ} {m δ : ℝ}

theorem general_bound (J : ℕ) (f : Expression)
    (mp : 1 ≤ m) (a : ‖V‖ ≤ 1) (b : ‖W‖ ≤ 1)
    (q : ‖1-V*W‖ ≤ 1) (t : ∀ x, ‖tr x‖ ≤ m * ‖x‖) :
    ‖approximate J tr V W f‖ ≤ 2^J * estimate m f := by
  have h : Admissible tr V W 0 m (1/2) :=
    ⟨by norm_num,mp,a,b,fun z => (by norm_num at z),by linarith only [q],t⟩
  exact (discounted J _ _).trans
    (mul_le_mul_of_nonneg_left (h.expression_fee J f) (by positivity))

theorem near_bound (J : ℕ) (f : Expression)
    (mp : 1 ≤ m) (a : ‖V‖ ≤ 1) (b : ‖W‖ ≤ 1) (e : Y*V = 1)
    (dp : 0 < δ) (du : δ ≤ 1/2) (q : ‖1-V*W‖ ≤ δ) (t : ∀ x, ‖tr x‖ ≤ m * ‖x‖) :
    ‖evaluate tr V Y f - approximate J tr V W f‖ ≤ estimate m f * (2*δ)^(J+1) := by
  have u : 1 ≤ (2*δ)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [du]
  have h : Admissible tr V W Y m (2*δ)⁻¹ := by
    refine ⟨by positivity,mp,a,b,fun _ => e,?_,t⟩
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [q]
  have w := remainder J (coefficients J tr V W f) (evaluate tr V Y f) u
  rw [inv_inv] at w
  exact w.trans (mul_le_mul_of_nonneg_right (h.expression_fee J f) (by positivity))

theorem exact_bound (J : ℕ) (f : Expression)
    (mp : 1 ≤ m) (a : ‖V‖ ≤ 1) (b : ‖W‖ ≤ 1) (e : W*V = 1)
    (q : V*W = 1) (t : ∀ x, ‖tr x‖ ≤ m * ‖x‖) :
    evaluate tr V W f = approximate J tr V W f := by
  let z := evaluate tr V W f - approximate J tr V W f
  by_contra ne
  have p : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let r := max 1 ((estimate m f+1)/‖z‖)
  have u : 1 ≤ r := le_max_left _ _
  have h : Admissible tr V W W m r :=
    ⟨zero_le_one.trans u,mp,a,b,fun _ => e,by rw [q,sub_self,norm_zero,zero_mul];norm_num,t⟩
  have l : estimate m f+1 ≤ ‖z‖*r := by
    rw [mul_comm,← div_le_iff₀ p]
    exact le_max_right _ _
  have w := h.expression_fee J f
  rw [fee,high,ite_eq_left u] at w
  have y : ‖z‖*r^(J+1) ≤ estimate m f :=
    (le_add_of_nonneg_left (low_pos J h.scale _)).trans w
  have v : r ≤ r^(J+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ u (show 1 ≤ J+1 by omega)
  linarith only [l,y,mul_le_mul_of_nonneg_left v p.le]

end Growth.ScalarGrid.Truncation

end
