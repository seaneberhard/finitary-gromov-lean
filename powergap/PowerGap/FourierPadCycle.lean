/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadReserve

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

theorem few_frequencies (base : divisorBase ≤ t) (rp : 0 < r) (hi : r ≤ t^580000) :
    ∃ D : Finset ℕ, D.card ≤ t^283000 ∧ (∀ j ∈ D, 0 < j ∧ j < r ∧ 2*j ≠ r) ∧
      (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r → j ∉ D → ∀ i, 0 < i → i ≤ t^282223 → ¬r ∣ j*i) := by
  let D := (candidateOrders r r (t^282223)).filter (fun j => j < r ∧ 2*j ≠ r)
  have big := divisorBase_start.trans base
  refine ⟨D,?_,?_,?_⟩
  · apply le_trans (card_filter_le _ _)
    apply le_trans (order_count rp _ _)
    apply le_trans (Nat.mul_le_mul_right _ (long_divisors base rp hi))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · intro j hj
    have h := mem_filter.mp hj
    exact ⟨(mem_filter.mp h.1).2.1,h.2⟩
  intro j jp jr e out i ip ib dv
  have q : r ∣ Nat.gcd r j * i := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right r _) dv
  have m := Nat.gcd_pos_of_pos_left j rp
  have a := Nat.le_of_dvd (Nat.mul_pos m ip) q
  have f : j/Nat.gcd r j ≤ i := by
    apply (mul_le_mul_iff_right₀ m).mp
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact jr.le.trans a
  exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),jp,f.trans ib⟩,jr,e⟩)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {J K : E →L[ℝ] E} {V : Rot E} {B L : ℕ}

open Front

/-- A high power has index divisible by the first high index, within the tested range. -/
theorem return_divides (s : ScalarList J K) (rp : 0 < r) (rb : r ≤ B)
    (first : 1/100 < bias J (V^r))
    (early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100)
    (sharp : ∀ i ≤ B, 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2)
    (i : ℕ) (ib : i ≤ B) (hit : 1/100 < bias J (V^i)) : r ∣ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases zero : i = 0
    · rw [zero]; exact dvd_zero r
    by_cases lo : i < r
    · exact False.elim (hit.not_ge (early i (by omega) lo))
    have v : 1-bias J ((V^r)⁻¹) ≤ (1/100)^2 := by
      rw [bias_reverse s]
      exact sharp r rb first
    have g := bias_step s (by norm_num) le_rfl (sharp i ib hit) v
    rw [show V^i*(V^r)⁻¹ = V^(i-r) by
      rw [mul_inv_eq_iff_eq_mul,←pow_add,Nat.sub_add_cancel (by omega)]] at g
    have sub := ih (i-r) (by omega) (by omega) g
    rw [←Nat.sub_add_cancel (by omega : r ≤ i)]
    exact dvd_add sub (dvd_refl _)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
