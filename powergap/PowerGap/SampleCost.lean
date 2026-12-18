/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingScale
public import PowerGap.SeparateLists
public import PowerGap.TripleTerms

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

theorem sample_fit (big : 600001 ≤ t) (ord : j ≤ t^98820) :
    (j:ℝ)*(2 / power t 161680) ≤ 2 / power t 62860 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (power_pos big _) (power_pos big _),
    mul_comm _ (2:ℝ),mul_assoc]
  have h : (j:ℝ) ≤ power t 98820 := Nat.cast_le.mpr ord
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h
    (power_pos big _).le).trans_eq (power_mul _ _ _)) (by norm_num)

theorem slot_power (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,pow_mul,Nat.cast_pow]

theorem order_room (big : 600001 ≤ t) (ord : j ≤ t^98820)
    : 100000*(j:ℝ)^5 ≤ (power t 300000)^4*((power t 140000)⁻¹)^5 ∧
      100000*((j:ℝ)^2)^5 ≤ (power t 300000)^4 := by
  have h : (j:ℝ) ≤ power t 98820 := Nat.cast_le.mpr ord
  constructor
  · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (power_pos big _) _),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h 5) (pow_nonneg (power_pos big _).le 5))
        (by norm_num : (0:ℝ) ≤ 100000)).trans ?_
    rw [slot_power,slot_power,power_mul,slot_power]
    exact power_gain big (by decide) (by norm_num)
  · rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
      (by norm_num : (0:ℝ) ≤ 100000)).trans ?_
    rw [slot_power,slot_power]
    exact power_gain big (by decide) (by norm_num)

theorem overlap_room (big : 600001 ≤ t) :
    2*(power t 152500)⁻¹ ≤ ((power t 76200)⁻¹)^2 := by
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (pow_pos (power_pos big _) _),one_mul,slot_power]
  exact power_gain big (by decide) (by norm_num)

theorem overlap_fee (big : 600001 ≤ t) (ord : j ≤ t^98820) :
    10^20*(1+(power t 76200)⁻¹*(2*(j:ℝ)))+100 ≤ (4*10^20)*power t 22620 := by
  have a : (power t 76200)⁻¹ * (j:ℝ) ≤ power t 22620 := by
    rw [inv_mul_le_iff₀ (power_pos big _),power_mul]
    exact (Nat.cast_le.mpr ord : (j:ℝ) ≤ power t 98820).trans (power_mono big (by decide))
  linarith only [power_one big 22620,a]

theorem triple_budget (big : 600001 ≤ t) (ord : j ≤ t^98820)
    {d : ℝ} (dp : 0 < d) (dim : d ≤ power t 300000) :
    100*(j:ℝ)^6 ≤ d*(power t 159000*samplingScale (power t 300000) d)^2 ∧
    (j:ℝ) ≤ power t 159000*samplingScale (power t 300000) d ∧
    (power t 76200)⁻¹*samplingScale (power t 300000) d*(j:ℝ)^2 ≤
      power t 159000*samplingScale (power t 300000) d := by
  have r : (j:ℝ) ≤ power t 98820 := Nat.cast_le.mpr ord
  have cl := samplingScale_one dp dim
  refine ⟨?_,?_,?_⟩
  · refine le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) r 6) (by norm_num : (0:ℝ) ≤ 100)).trans ?_) (overlap_scale dp dim)
    rw [slot_power,slot_power,power_mul]
    exact power_gain big (by decide) (by norm_num)
  · exact (r.trans (power_mono big (by decide : 98820 ≤ 159000))).trans
      (le_mul_of_one_le_right (power_pos big _).le cl)
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans cl)
  rw [inv_mul_le_iff₀ (power_pos big _),power_mul]
  refine (pow_le_pow_left₀ (by positivity) r 2).trans ?_
  rw [slot_power]
  exact power_mono big (by decide)

theorem sample_due (big : 600001 ≤ t) (ord : j ≤ t^98820)
    (fit : (j:ℝ)*(2 / power t 161680) ≤ 2 / power t 62860) :
    2*((2 / power t 161680)*(10^20*(2*(power t 140000)⁻¹)+100*(power t 140000)⁻¹) +
      (2 / power t 161680)^2*(10^20*(1+(power t 76200)⁻¹*(2*(j:ℝ)))+100) +
      (2 / power t 161680)^3*(7*power t 159000) +
      (2 / power t 161680)^4*(5*(j:ℝ)^3) +
      2*((j:ℝ)*(2 / power t 161680))^5) ≤ (power t 300517)⁻¹ := by
  have p := power_pos big 161680
  have a : 2 / power t 161680 * (10^20*(2*(power t 140000)⁻¹)+100*(power t 140000)⁻¹) ≤ (2*(10^20*2+100)) / power t 300525 := by
    rw [← mul_assoc,← add_mul,← div_eq_mul_inv,div_mul_div_comm,power_mul]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  have b : (2 / power t 161680)^2*(10^20*(1+(power t 76200)⁻¹*(2*(j:ℝ)))+100) ≤ (16*10^20) / power t 300525 := by
    have y := overlap_fee big ord
    refine (mul_le_mul_of_nonneg_left y (sq_nonneg (2 / power t 161680))).trans ?_
    rw [div_pow,slot_power,div_mul_eq_mul_div,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^2*(4*10^20) = 16*10^20 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have c : (2 / power t 161680)^3*(7*power t 159000) ≤ 56 / power t 300525 := by
    rw [div_pow,div_mul_eq_mul_div,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^3*7 = 56 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have f : (2 / power t 161680)^4*(5*(j:ℝ)^3) ≤ 80 / power t 300525 := by
    have r : (j:ℝ) ≤ power t 98820 := Nat.cast_le.mpr ord
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r 3) (by norm_num : (0:ℝ) ≤ 5))
        (by positivity : 0 ≤ (2 / power t 161680)^4)).trans ?_
    rw [div_pow,div_mul_eq_mul_div,slot_power,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^4*5 = 80 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have d : 2*((j:ℝ)*(2 / power t 161680))^5 ≤ 64 / power t 300525 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fit 5)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow,← mul_div_assoc,slot_power,show (2:ℝ)*2^5 = 64 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add a b) c) f) d)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_div,← add_div,← add_div,← add_div,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  have u : (600001:ℝ)^4 ≤ power t 4 := by
    simpa only [slot_power] using pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 600001) (power_big big 1 le_rfl) 4
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ)*(2*(10^20*2+100)+16*10^20+56+80+64) ≤ 600001^4).trans u)
    (power_pos big _).le).trans ?_
  rw [power_mul]
  exact power_mono big (by decide)

open InnerProductSpace
variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem choose_lists (big : 600001 ≤ t) (ord : Fintype.card I ≤ t^98820)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (b : OrthonormalBasis D ℝ E) (rank : t^260598 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^300000)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (small : ∀ i : I, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*(threshold t*dimensionFactor t (finrank ℝ E))) :
    ∃ u : I → Table (Fin (t^161680)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 300517)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^161680)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^161680) := ⟨by positivity⟩
  have h := sample_fit big ord
  have l : 2 / power t 62860 ≤ 1/2 := by
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 62860 (by decide)]
  have r : power t 260598 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr rank
  have pos := (power_pos big _).trans_le r
  have bound : (finrank ℝ E:ℝ) ≤ power t 300000 := Nat.cast_le.mpr dim
  let c := samplingScale (power t 300000) (finrank ℝ E)
  have cl : 1 ≤ c := samplingScale_one pos bound
  have cp := zero_lt_one.trans_le cl
  obtain ⟨s,u⟩ := order_room big ord
  have q := threshold_pos big
  have wp := power_pos big 76200
  have triple : 100*(Fintype.card I:ℝ)^2 ≤ (finrank ℝ E:ℝ) := by
    have t₀ : (Fintype.card I:ℝ) ≤ power t 98820 := Nat.cast_le.mpr ord
    refine le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t₀ 2) (by norm_num : (0:ℝ) ≤ 100)).trans ?_) r
    rw [slot_power]
    exact power_gain big (by decide) (by norm_num)
  obtain ⟨due,lo,mid⟩ := triple_budget big ord pos bound
  have f := power_pos big 140000
  have r₁ : threshold t ≤ (power t 140000)⁻¹ :=
    inv_anti₀ f (power_mono big (by decide : 140000 ≤ 152500))
  refine separate_lists _ b norm small pos flat (mul_nonneg q.le cp.le)
    (mul_le_mul_of_nonneg_right r₁ cp.le) (s.trans (fifth_scale pos bound (inv_nonneg.mpr f.le))) (mul_nonneg (inv_nonneg.mpr wp.le) cp.le)
    cp.le (overlap_scale_small cl (overlap_room big))
    (u.trans (fifth_identity pos bound)) triple due lo mid ?_
    (mul_pos (inv_pos.mpr (power_pos big _)) cp) ?_
  · rw [Fintype.card_fin]
    exact h.trans l
  rw [Fintype.card_fin]
  have p := power_pos big 161680
  have b := triple_terms cl (by positivity) (by positivity) (by positivity) (sample_due big ord h)
  rw [mul_assoc ((2 / power t 161680)^3),mul_assoc 7] at b
  exact b

end Sketch
end BGT.Gap.Power.Rotations
