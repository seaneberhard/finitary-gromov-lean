/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableCell
public import PowerGap.StableSquare
public import PowerGap.StepLocal
public import PowerGap.AlphabetSpread

/-! A large subpacking whose differences fix the chosen exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem step_partition (g : I → ℕ) (large : (s.image g).card*N < s.card) :
    ∃ a ⊆ s, N < a.card ∧ ∀ x ∈ a, ∀ y ∈ a, g x = g y := by
  classical
  by_contra bad
  have step (b) (_ : b ∈ s.image g) : (s.filter (fun i => g i = b)).card ≤ N :=
    le_of_not_gt fun more => bad ⟨_,filter_subset _ _,more,fun x hx y hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  apply large.not_ge
  rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, g x ∈ s.image g from fun x hx => mem_image_of_mem g hx)]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum step

variable [Finite I]

theorem step_record (p : Ready big i h S R J K) (sub : s ⊆ S)
    (many : 2^(finrank ℝ E*t^1899995) < s.card)
    (rank : finrank ℝ P ≤ 4*t^(splitSize t (finrank ℝ E)))
    (stable : Fixed (relatives S R) id P.starProjection (blockTrack t i h*tower t 1164975)) :
    ∃ a ⊆ s, 2^(finrank ℝ E*t^1899994) < a.card ∧
      ∀ X ∈ relatives a R, ∀ v ∈ P, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖ := by
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let F := fun a => (R x)⁻¹*R a
  have f : Fixed s F P.starProjection (tower t 1164750)⁻¹ := by
    intro a ha
    have y := stable (F a) (mem_image.mpr ⟨(x,a),mem_product.mpr ⟨sub hx,sub ha⟩,rfl⟩)
    refine y.trans ((mul_le_mul_of_nonneg_left (tower_mono big (by decide : 1164975 ≤ 1165010))
      (turn_positive big i h).le).trans (turn_tiny big p.index p.stage))
  have v := stable_charge big (Nat.zero_le (t^1899939)) (stable_square big p.rank rank)
  rw [zero_mul,mul_zero,add_zero] at v
  obtain ⟨g,b,l⟩ := record f (inv_pos.mpr (tower_pos _ _)).le (freeze_precision big) v
  have u : finrank ℝ E*t^1899968+finrank ℝ E*t^1899994 ≤ finrank ℝ E*t^1899995 := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))
  obtain ⟨a,inc,large,same⟩ := step_partition g
    ((Nat.mul_le_mul_right (2^(finrank ℝ E*t^1899994)) b).trans_lt (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) u).trans_lt many))
  refine ⟨a,inc,large,?_⟩
  intro X hX z hz
  obtain ⟨⟨y,w⟩,h,rfl⟩ := mem_image.mp hX
  obtain ⟨hy,hw⟩ := mem_product.mp h
  have m := l w (inc hw) y (inc hy) (same w hw y hy) ⟨z,hz⟩
  change ‖(R x).symm (R w z)-(R x).symm (R y z)‖ ≤ (tower t 9)⁻¹*‖z‖ at m
  rw [← map_sub,LinearIsometryEquiv.norm_map] at m
  change ‖(R y).symm (R w z)-z‖ ≤ _
  rwa [← (R y).norm_map ((R y).symm (R w z)-z),map_sub,LinearIsometryEquiv.apply_symm_apply]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
