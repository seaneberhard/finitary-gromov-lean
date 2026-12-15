import Vtlean.Finitary.WordBalls
import Vtlean.Finitary.CoefficientSpace

/-! # Pointwise coefficient differences without the norm of the evaluation vector -/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- A uniform right-generator bound telescopes along every actual word. -/
theorem abs_sub_le_wordBall (S : Finset G) (f : G → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hstep : ∀ x s, s ∈ S → |f (x * s) - f x| ≤ C)
    {n : ℕ} {g : G} (hg : g ∈ wordBall S n) (x : G) :
    |f (x * g) - f x| ≤ (n : ℝ) * C := by
  induction n generalizing g with
  | zero =>
      have : g = 1 := by simpa using hg
      simp [this]
  | succ n ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (show g ∈ wordBall S n * insert 1 S by
        simpa [wordBall, pow_succ] using hg)
      have hb' : |f (x * a * b) - f (x * a)| ≤ C := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simpa using hC
        · exact hstep (x * a) b hb
      have ht := abs_sub_le (f (x * a * b)) (f (x * a)) (f x)
      have hi := ih ha
      rw [← mul_assoc]
      push_cast
      linarith

/-- Differences between two points in balls are bounded by the sum of their radii. -/
theorem abs_sub_le_two_wordBalls (S : Finset G) (f : G → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hstep : ∀ x s, s ∈ S → |f (x * s) - f x| ≤ C)
    {m n : ℕ} {a b : G} (ha : a ∈ wordBall S m) (hb : b ∈ wordBall S n) :
    |f a - f b| ≤ ((m + n : ℕ) : ℝ) * C := by
  have h1 := abs_sub_le_wordBall S f hC hstep ha 1
  have h2 := abs_sub_le_wordBall S f hC hstep hb 1
  simp only [one_mul] at h1 h2
  have ht := abs_sub_le (f a) (f 1) (f b)
  rw [abs_sub_comm (f 1) (f b)] at ht
  push_cast
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq G] in
/-- The averaged gradient bound gives a pointwise generator bound of `sqrt(card S)`. -/
theorem coefficient_step_le_of_gradient (ρ : G →* E ≃ₗᵢ[ℝ] E) (k v : E)
    (S : Finset G) (hS : S.Nonempty)
    (hgradient : ∀ x, (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    (x s : G) (hs : s ∈ S) :
    |coefficientMap ρ k v (x * s) - coefficientMap ρ k v x| ≤ Real.sqrt S.card * ‖v‖ := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hsum := mul_le_mul_of_nonneg_left (hgradient x) hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hsum
  have hone := Finset.single_le_sum
    (fun t (_ : t ∈ S) => sq_nonneg (coefficientMap ρ k v (x * t) - coefficientMap ρ k v x)) hs
  have hroot := Real.sq_sqrt hc.le
  have hnonneg : 0 ≤ Real.sqrt S.card * ‖v‖ := by positivity
  nlinarith [sq_abs (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x)]

/-- The pointwise Lipschitz estimate on two actual balls uses no bound on `‖k‖`. -/
theorem coefficient_two_wordBalls_le (ρ : G →* E ≃ₗᵢ[ℝ] E) (k v : E)
    (S : Finset G) (hS : S.Nonempty)
    (hgradient : ∀ x, (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    {m n : ℕ} {a b : G} (ha : a ∈ wordBall S m) (hb : b ∈ wordBall S n) :
    |coefficientMap ρ k v a - coefficientMap ρ k v b| ≤
      ((m + n : ℕ) : ℝ) * Real.sqrt S.card * ‖v‖ := by
  have h := abs_sub_le_two_wordBalls S (coefficientMap ρ k v) (by positivity)
    (coefficient_step_le_of_gradient ρ k v S hS hgradient) ha hb
  simpa only [mul_assoc] using h

end Vtlean.Finitary
