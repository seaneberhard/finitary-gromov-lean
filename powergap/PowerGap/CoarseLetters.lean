/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwoStage
public import PowerGap.AlphabetSpread
public import PowerGap.AscentPrecision

/-! A packing at inverse hundredth power resolution, with the same leading exponent in the logarithm of its cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem all_scales (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {a b : ℕ} (size : t^b ≤ finrank ℝ E) (fit : 153100+(a+a)<b) :
    Mixes law (invPower t a) := by
  have dim : power t b ≤ dR E := by unfold power dR; exact_mod_cast size
  have rank : dR Q ≤ power t 153100 := by
    refine le_trans ?_ (power_mono big (by decide : 153000 ≤ 153100))
    unfold power dR; exact_mod_cast d.rank
  apply mixes_of_design p d
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ ((power_pos big _).trans_le dim) (power_pos big _),one_mul]
  have a : 64*(dR Q+1) ≤ 128*power t 153100 := by linarith only [rank,power_one big 153100]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans dim

theorem coarse_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^235160) < f.card := by
  let := Ready.nontrivial p
  by_cases high : t^250000 ≤ finrank ℝ E
  · have u : 2*(invPower t 32440)^2 ≤ invPower t 64810 := by
      rw [sq,invPower_mul]
      exact invPower_gain big (by decide) (by norm_num)
    obtain ⟨s,ss,large,far⟩ := Ready.letter_packing p (invPower_pos big _) u
    exact block_amplify big finrank_pos (Ready.has_one p) (relatives_inv _ _) Subset.rfl
      (fun _ => atom_word p d) (all_scales p d high (by decide)) ss far
      (((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (finrank ℝ E)
        (Nat.pow_le_pow_right (by omega : 0 < t)
          (by decide : 235160+10 ≤ 235196)))).trans_lt large)) j
  have u : 2*(invPower t 16000)^2 ≤ invPower t 14810 := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by decide) (by norm_num)
  obtain ⟨s,ss,large,far⟩ := Ready.scaled_packing (u := 14810) (le_of_not_ge high) p (invPower_pos big _) u
  exact direct_amplify big finrank_pos (Ready.has_one p) (relatives_inv _ _) Subset.rfl
    (fun _ => atom_word p d) (all_scales p d p.rank (by decide)) ss far
    (((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (finrank ℝ E)
      (Nat.pow_le_pow_right (by omega : 0 < t)
        (by decide : 235160+5 ≤ 235196)))).trans_lt large)) j

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
