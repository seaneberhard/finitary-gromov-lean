/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingScale
public import PowerGap.SharpLists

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

theorem sample_fit (big : 600001 ≤ t) (ord : j ≤ t^78420) :
    (j:ℝ)*(2 / power t 190200) ≤ 2 / power t 111780 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (power_pos big _) (power_pos big _),
    mul_comm _ (2:ℝ),mul_assoc]
  have h : (j:ℝ) ≤ power t 78420 := Nat.cast_le.mpr ord
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h
    (power_pos big _).le).trans_eq (power_mul _ _ _)) (by norm_num)

theorem slot_power (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,pow_mul,Nat.cast_pow]

theorem order_room (big : 600001 ≤ t) (ord : j ≤ t^78420)
    {d : ℝ} (rank : power t 268748 ≤ d) :
    1000*(j:ℝ)^3 ≤ (power t 300000)^2*((power t 112000)⁻¹)^3 ∧ 100*(j:ℝ)^4 ≤ d*(power t 40000)^2 := by
  have h : (j:ℝ) ≤ power t 78420 := Nat.cast_le.mpr ord
  constructor
  · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (power_pos big _) _)]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h 3) (pow_nonneg (power_pos big _).le 3))
        (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
    rw [slot_power,slot_power,power_mul,slot_power]
    exact power_gain big (by decide) (by norm_num)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4)
      (by norm_num : (0:ℝ) ≤ 100)).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right rank (sq_nonneg _)))
    rw [slot_power,slot_power,power_mul]
    exact power_gain big (by decide) (by norm_num)

theorem overlap_room (big : 600001 ≤ t) {d : ℝ} (rank : power t 268748 ≤ d) :
    2*((power t 112000)⁻¹ * samplingScale (power t 300000) d) ≤ ((power t 40000)⁻¹)^2 := by
  have dp := (power_pos big _).trans_le rank
  have e : 2*power t 300000*(power t 40000)^2 ≤ power t 112000*d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rank (power_pos big _).le)
    rw [slot_power,mul_assoc,power_mul,power_mul]
    exact power_gain big (by decide) (by norm_num)
  rw [samplingScale,inv_mul_eq_div,inv_pow,← one_div,div_div,
      ← mul_div_assoc,div_le_div_iff₀ (by have := power_pos big 112000; positivity)
        (by have := power_pos big 40000; positivity)]
  linarith only [e]

theorem overlap_fee (big : 600001 ≤ t) (ord : j ≤ t^78420) :
    1+(power t 40000)⁻¹*(2*(j:ℝ))+power t 40000 ≤ 4*power t 40000 := by
  have e : (j:ℝ) ≤ (power t 40000)^2 := by
    rw [slot_power]
    exact (Nat.cast_le.mpr ord : (j:ℝ) ≤ power t 78420).trans (power_mono big (by decide))
  have p := power_pos big 40000
  have a : (power t 40000)⁻¹ * (j:ℝ) ≤ power t 40000 := by
    rw [inv_mul_le_iff₀ p,← sq]
    exact e
  linarith only [power_one big 40000,a]

theorem sample_due (big : 600001 ≤ t) (ord : j ≤ t^78420)
    (fit : (j:ℝ)*(2 / power t 190200) ≤ 2 / power t 111780) :
    2*((2 / power t 190200)*(7*(power t 112000)⁻¹) +
      (2 / power t 190200)^2*(1+(power t 40000)⁻¹*(2*(j:ℝ))+power t 40000) +
      2*((j:ℝ)*(2 / power t 190200))^3) ≤ (power t 300517)⁻¹ := by
  have p := power_pos big 190200
  have a : 2 / power t 190200 * (7*(power t 112000)⁻¹) ≤ 14 / power t 300518 := by
    rw [← div_eq_mul_inv,div_mul_div_comm,power_mul,show (2:ℝ)*7 = 14 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  have b : (2 / power t 190200)^2*(1+(power t 40000)⁻¹*(2*(j:ℝ))+power t 40000) ≤ 16 / power t 300518 := by
    have y := overlap_fee big ord
    refine (mul_le_mul_of_nonneg_left y (sq_nonneg (2 / power t 190200))).trans ?_
    rw [div_pow,slot_power,div_mul_eq_mul_div,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^2*4 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have c : 2*((j:ℝ)*(2 / power t 190200))^3 ≤ 16 / power t 300518 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fit 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow,← mul_div_assoc,slot_power,show (2:ℝ)*2^3 = 16 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) c) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_div,← add_div,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big (by decide) (by norm_num)

open InnerProductSpace
variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem choose_lists (big : 600001 ≤ t) (ord : Fintype.card I ≤ t^78420)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (b : OrthonormalBasis D ℝ E) (rank : t^268748 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^300000)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (small : ∀ i : I, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*threshold t) :
    ∃ u : I → Table (Fin (t^190200)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 300517)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^190200)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^190200) := ⟨by positivity⟩
  have h := sample_fit big ord
  have l : 2 / power t 111780 ≤ 1/2 := by
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 111780 (by decide)]
  have r : power t 268748 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr rank
  have pos := (power_pos big _).trans_le r
  have bound : (finrank ℝ E:ℝ) ≤ power t 300000 := Nat.cast_le.mpr dim
  let c := samplingScale (power t 300000) (finrank ℝ E)
  have cl : 1 ≤ c := samplingScale_one pos bound
  have cp := zero_lt_one.trans_le cl
  obtain ⟨s,u⟩ := order_room big ord r
  have q := threshold_pos big
  have larger (i : I) := (small i).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q.le cl) (by norm_num : (0:ℝ) ≤ 2))
  have wp := power_pos big 40000
  refine sharp_lists _ b norm larger pos flat (mul_nonneg q.le cp.le)
    (s.trans (cubic_scale pos bound q.le)) (inv_nonneg.mpr wp.le) wp.le (overlap_room big r) u ?_
    (mul_pos (inv_pos.mpr (power_pos big _)) cp) ?_
  · rw [Fintype.card_fin]
    exact h.trans l
  rw [Fintype.card_fin]
  have p := power_pos big 190200
  exact sample_inflate cl (by positivity) (by positivity) (sample_due big ord h)

end Sketch
end BGT.Gap.Power.Rotations
