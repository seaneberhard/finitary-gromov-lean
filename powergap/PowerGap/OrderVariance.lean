/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderSum
public import PowerGap.TotalPurity

/-! Weighted variance using the total one-slot and two-slot purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem second_piece (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (v : (I → D) → E) (s : Finset I) :
    quad (piece M s) (pairs v) ≤ (2 / (Fintype.card M:ℝ))^s.card * purity (splitSet s D) v := by
  rw [piece_cut,contract_quad,← Fintype.card_coe]
  exact (kprod_bound M).control _

theorem ordered_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^3 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (order_sum _ p fit ?_).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · intro s _
    refine (second_piece M v s).trans (mul_le_of_le_one_right (pow_nonneg p _) ?_)
    exact (purity_le _ v).trans ((pow_le_pow_left₀
      (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left first p)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [piece_one,contract_quad]
    exact (oneK_bound M).control _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left second (sq_nonneg β))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

end Sketch
end BGT.Gap.Power.Rotations
