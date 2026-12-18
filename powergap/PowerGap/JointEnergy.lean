/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaddedEnergy

/-! Select the same independent sign lists for the covariance approximation and the padded energy bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [DecidableEq D] {θ : ℝ}

theorem sample_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      ↑(Fintype.card I)*(2 / Fintype.card M)*θ + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^2 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let f := due (2 / Fintype.card M : ℝ) θ
  have b (s : Finset I) (h : s ∈ univ.powerset.erase ∅) :
      quad (piece M s) (pairs v) ≤ f s.card :=
    piece_bound _ norm small s (mem_erase.mp h).1
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,due],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact due_total _ (by positivity) fit θ

theorem joint_budget {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {a b : ℝ} (ap : 0 < a) (bp : 0 < b)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x)
    (s : univ.expect f ≤ a) (t : univ.expect g ≤ b) :
    ∃ x, f x ≤ 2*a ∧ g x ≤ 2*b := by
  obtain ⟨x,h⟩ := mean_witness fun x => b*f x + a*g x
  rw [expect_add_distrib,← mul_expect,← mul_expect] at h
  have u := h.trans (add_le_add (mul_le_mul_of_nonneg_left s bp.le) (mul_le_mul_of_nonneg_left t ap.le))
  exact ⟨x,le_of_mul_le_mul_left (by linarith only [u,mul_nonneg ap.le (gp x)]) bp,
    le_of_mul_le_mul_left (by linarith only [u,mul_nonneg bp.le (fp x)]) ap⟩

theorem joint_lists (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a) (c : 2*((Fintype.card I:ℝ)*(2 / Fintype.card M)*θ +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^2) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    ((sample_variance M n small fit).trans (by linarith only [c])) (pad_bound M n fit)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
