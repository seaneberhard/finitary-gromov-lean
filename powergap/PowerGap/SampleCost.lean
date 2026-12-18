/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointEnergy

/-! Integer budgets for sampling. We keep the bounds in terms of the single dimension parameter throughout. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i j k : ℕ}

def power (t k : ℕ) : ℝ := ↑(t^k : ℕ)

theorem power_mul (t i j : ℕ) : power t i * power t j = power t (i+j) := by
  simp only [power,pow_add,Nat.cast_mul]

theorem power_mono (big : 600001 ≤ t) (ij : i ≤ j) : power t i ≤ power t j :=
  Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) ij)

theorem power_pos (big : 600001 ≤ t) (j : ℕ) : 0 < power t j := by
  have p : 0 < t := by omega
  unfold power
  positivity

theorem power_one (big : 600001 ≤ t) (j : ℕ) : 1 ≤ power t j := by
  simpa [power] using power_mono big (Nat.zero_le j)

theorem power_big (big : 600001 ≤ t) (j : ℕ) (jp : 1 ≤ j) :
    600001 ≤ power t j := by
  have h : (600001:ℝ) ≤ power t 1 := by
    unfold power
    rw [pow_one]
    exact_mod_cast big
  exact h.trans (power_mono big jp)

theorem power_gain (big : 600001 ≤ t) (ij : i < j) {x : ℝ} (le : x ≤ 600001) :
    x * power t i ≤ power t j := by
  refine (mul_le_mul_of_nonneg_right (le.trans (power_big big 1 le_rfl))
    (power_pos big i).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

theorem sample_fit (big : 600001 ≤ t) (ord : j ≤ t^65020) :
    (j:ℝ)*(2 / power t 222000) ≤ 2 / power t 156980 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (power_pos big _) (power_pos big _),
    mul_comm _ (2:ℝ),mul_assoc]
  have h : (j:ℝ) ≤ power t 65020 := Nat.cast_le.mpr ord
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h
    (power_pos big _).le).trans_eq (power_mul _ _ _)) (by norm_num)

theorem sample_due (big : 600001 ≤ t) {x : ℝ} (xp : 0 ≤ x)
    (fit : x ≤ 2 / power t 156980) :
    2*(x*(2*threshold t) + 2*x^2) ≤ (power t 313779)⁻¹ := by
  have p := threshold_pos big
  have r := power_pos big 156980
  have a : x*(2*threshold t) ≤ 4 / power t 313780 := by
    refine (mul_le_mul_of_nonneg_right fit (by positivity : 0 ≤ 2*threshold t)).trans_eq ?_
    change 2 / power t 156980 * (2*(power t 156800)⁻¹) = _
    rw [← div_eq_mul_inv,div_mul_div_comm,power_mul]
    norm_num
  have b : 2*x^2 ≤ 8 / power t 313780 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp fit 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow,← mul_div_assoc,sq (power t _),power_mul,show (2:ℝ)*2^2 = 8 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_div,← mul_div_assoc,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big (by decide) (by norm_num)

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem choose_lists (big : 600001 ≤ t) (ord : Fintype.card I ≤ t^65020)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ 2*threshold t) :
    ∃ u : I → Table (Fin (t^222000)) D,
      ‖sampled u v - raw v‖^2 ≤ (power t 313779)⁻¹ ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^222000)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^222000) := ⟨by positivity⟩
  have h := sample_fit big ord
  have l : 2 / power t 156980 ≤ 1/2 := by
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 156980 (by decide)]
  refine joint_lists _ norm small ?_ (inv_pos.mpr (power_pos big _)) ?_
  · rw [Fintype.card_fin]
    exact h.trans l
  rw [Fintype.card_fin]
  exact sample_due big (by positivity) h

end Sketch
end BGT.Gap.Power.Rotations
