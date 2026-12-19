/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingScale
public import PowerGap.SeventhLists
public import PowerGap.SeventhTerms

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

theorem sample_fit (big : 600001 ≤ t) (ord : j ≤ t^15000) :
    (j:ℝ)*(2 / power t 200150) ≤ 2 / power t 185150 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (power_pos big _) (power_pos big _),
    mul_comm _ (2:ℝ),mul_assoc]
  have h : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h
    (power_pos big _).le).trans_eq (power_mul _ _ _)) (by norm_num)

theorem slot_power (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,pow_mul,Nat.cast_pow]

theorem power_gain_two (big : 600001 ≤ t) (ij : i+2 ≤ j) {x : ℝ} (le : x ≤ 600001^2) :
    x * power t i ≤ power t j := by
  refine (mul_le_mul_of_nonneg_right (le.trans (pow_le_pow_left₀
    (by norm_num) (power_big big 1 le_rfl) 2)) (power_pos big i).le).trans ?_
  rw [slot_power,power_mul]
  exact power_mono big (by omega)

theorem order_room (big : 600001 ≤ t) (ord : j ≤ t^15000)
    : 10^7*(j:ℝ)^7 ≤ (power t 300000)^6*((power t 100700)⁻¹)^7 ∧
      100000*((j:ℝ)^2)^5 ≤ (power t 300000)^4 := by
  have h : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
  constructor
  · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (power_pos big _) _),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h 7) (pow_nonneg (power_pos big _).le 7))
        (by norm_num : (0:ℝ) ≤ 10^7)).trans ?_
    rw [slot_power,slot_power,power_mul,slot_power]
    exact power_gain_two big (by decide) (by norm_num)
  · rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
      (by norm_num : (0:ℝ) ≤ 100000)).trans ?_
    rw [slot_power,slot_power]
    exact power_gain big (by decide) (by norm_num)

theorem overlap_room (big : 600001 ≤ t) :
    2*(power t 100750)⁻¹ ≤ ((power t 50349)⁻¹)^2 := by
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (pow_pos (power_pos big _) _),one_mul,slot_power]
  exact power_gain big (by decide) (by norm_num)

theorem overlap_fee {a b c : ℕ} (big : 600001 ≤ t) (ord : j ≤ t^a) (room : a ≤ b+c) :
    10^20*(1+(power t b)⁻¹*(2*(j:ℝ)))+100 ≤ (4*10^20)*power t c := by
  have u : (power t b)⁻¹ * (j:ℝ) ≤ power t c := by
    rw [inv_mul_le_iff₀ (power_pos big _),power_mul]
    exact (Nat.cast_le.mpr ord : (j:ℝ) ≤ power t a).trans (power_mono big room)
  linarith only [power_one big c,u]

theorem incident_room (big : 600001 ≤ t) (ord : j ≤ t^15000) {c : ℝ} (p : 1 ≤ c) :
    (j:ℝ)^5*(2*((power t 100750)⁻¹*c))^4 ≤ c^5 := by
  refine incident_scale p ?_ (power_pos big _)
  have a : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 5)
    (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  rw [slot_power,slot_power]
  exact power_gain big (by decide) (by norm_num)

theorem triple_budget (big : 600001 ≤ t) (ord : j ≤ t^15000)
    {d : ℝ} (dp : 0 < d) (dim : d ≤ power t 300000) :
    samplingScale (power t 300000) d*(j:ℝ) ≤ power t 140000*samplingScale (power t 300000) d ∧
    (power t 50349)⁻¹*samplingScale (power t 300000) d*(j:ℝ)^2 ≤
      power t 140000*samplingScale (power t 300000) d := by
  have r : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
  have cl := samplingScale_one dp dim
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (r.trans (power_mono big (by decide))) (zero_le_one.trans cl)
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans cl)
  rw [inv_mul_le_iff₀ (power_pos big _),power_mul]
  refine (pow_le_pow_left₀ (by positivity) r 2).trans ?_
  rw [slot_power]
  exact power_mono big (by decide)

theorem sample_due (big : 600001 ≤ t) (ord : j ≤ t^15000)
    (fit : (j:ℝ)*(2 / power t 200150) ≤ 2 / power t 185150) :
    2*((2 / power t 200150)*(10^20*(2*(power t 100700)⁻¹)+100*(power t 100700)⁻¹) +
      (2 / power t 200150)^2*(10^20*(10^20*1+100)+100) +
      (2 / power t 200150)^3*(10^36*power t 140000) +
      (2 / power t 200150)^4*(10^36*power t 140000*(j:ℝ)) +
      (2 / power t 200150)^5*(6*(j:ℝ)^4) +
      (2 / power t 200150)^6*(7*(j:ℝ)^5) +
      2*((j:ℝ)*(2 / power t 200150))^7) ≤ (power t 300517)⁻¹ := by
  have p := power_pos big 200150
  have a : 2 / power t 200150 * (10^20*(2*(power t 100700)⁻¹)+100*(power t 100700)⁻¹) ≤ (2*(10^20*2+100)) / power t 300525 := by
    rw [← mul_assoc,← add_mul,← div_eq_mul_inv,div_mul_div_comm,power_mul]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  have b : (2 / power t 200150)^2*(10^20*(10^20*1+100)+100) ≤ (16*10^40) / power t 300525 := by
    rw [div_pow,slot_power,div_mul_eq_mul_div]
    refine div_le_div₀ (by norm_num) (by norm_num) (power_pos big _) (power_mono big (by decide))
  have c : (2 / power t 200150)^3*(10^36*power t 140000) ≤ (8*10^36) / power t 300525 := by
    rw [div_pow,div_mul_eq_mul_div,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^3*10^36 = 8*10^36 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have f : (2 / power t 200150)^4*(10^36*power t 140000*(j:ℝ)) ≤ (16*10^36) / power t 300525 := by
    have r : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 10^36) (power_pos big _).le)) (by positivity : 0 ≤ (2 / power t 200150)^4)).trans ?_
    rw [mul_assoc (10^36:ℝ),power_mul,div_pow,div_mul_eq_mul_div,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^4*10^36 = 16*10^36 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have e : (2 / power t 200150)^5*(6*(j:ℝ)^4) ≤ 192 / power t 300525 := by
    have r : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r 4) (by norm_num : (0:ℝ) ≤ 6))
        (by positivity : 0 ≤ (2 / power t 200150)^5)).trans ?_
    rw [div_pow,div_mul_eq_mul_div,slot_power,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^5*6 = 192 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have g : (2 / power t 200150)^6*(7*(j:ℝ)^5) ≤ 448 / power t 300525 := by
    have r : (j:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r 5) (by norm_num : (0:ℝ) ≤ 7))
        (by positivity : 0 ≤ (2 / power t 200150)^6)).trans ?_
    rw [div_pow,div_mul_eq_mul_div,slot_power,slot_power,
      div_le_div_iff₀ (power_pos big _) (power_pos big _)]
    rw [mul_assoc,mul_assoc,power_mul,← mul_assoc,show (2:ℝ)^6*7 = 448 by norm_num]
    exact mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)
  have d : 2*((j:ℝ)*(2 / power t 200150))^7 ≤ 256 / power t 300525 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fit 7)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow,← mul_div_assoc,slot_power,show (2:ℝ)*2^7 = 256 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (power_pos big _) (power_mono big (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add a b) c) f) e) g) d)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_div,← add_div,← add_div,← add_div,← add_div,← add_div,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  have u : (600001:ℝ)^8 ≤ power t 8 := by
    simpa only [slot_power] using pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 600001) (power_big big 1 le_rfl) 8
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ)*(2*(10^20*2+100)+16*10^40+8*10^36+16*10^36+192+448+256) ≤ 600001^8).trans u)
    (power_pos big _).le).trans ?_
  rw [power_mul]

open InnerProductSpace
variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem choose_lists (big : 600001 ≤ t) (ord : Fintype.card I ≤ t^15000)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (b : OrthonormalBasis D ℝ E) (rank : t^215398 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^300000)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (small : ∀ i : I, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*(threshold t*dimensionFactor t (finrank ℝ E))) :
    ∃ u : I → Table (Fin (t^200150)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 300517)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^200150)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^200150) := ⟨by positivity⟩
  have h := sample_fit big ord
  have l : 2 / power t 185150 ≤ 1/2 := by
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 185150 (by decide)]
  have r : power t 215398 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr rank
  have pos := (power_pos big _).trans_le r
  have bound : (finrank ℝ E:ℝ) ≤ power t 300000 := Nat.cast_le.mpr dim
  let c := samplingScale (power t 300000) (finrank ℝ E)
  have cl : 1 ≤ c := samplingScale_one pos bound
  have cp := zero_lt_one.trans_le cl
  obtain ⟨s,u⟩ := order_room big ord
  have q := threshold_pos big
  have wp := power_pos big 50349
  have triple : 100*(Fintype.card I:ℝ)^2 ≤ (finrank ℝ E:ℝ) := by
    have t₀ : (Fintype.card I:ℝ) ≤ power t 15000 := Nat.cast_le.mpr ord
    refine le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t₀ 2) (by norm_num : (0:ℝ) ≤ 100)).trans ?_) r
    rw [slot_power]
    exact power_gain big (by decide) (by norm_num)
  obtain ⟨lo,mid⟩ := triple_budget big ord pos bound
  have f := power_pos big 100700
  have r₁ : threshold t ≤ (power t 100700)⁻¹ :=
    inv_anti₀ f (power_mono big (by decide : 100700 ≤ 100750))
  refine seventh_lists _ b norm small pos flat (mul_nonneg q.le cp.le)
    (mul_le_mul_of_nonneg_right r₁ cp.le) (s.trans (seventh_scale pos bound (inv_nonneg.mpr f.le))) (mul_nonneg (inv_nonneg.mpr wp.le) cp.le)
    cp.le (overlap_scale_small cl (overlap_room big))
    (incident_room big ord cl) (u.trans (fifth_identity pos bound)) triple cl lo mid ?_
    (mul_pos (inv_pos.mpr (power_pos big _)) cp) ?_
  · rw [Fintype.card_fin]
    exact h.trans l
  rw [Fintype.card_fin]
  have p := power_pos big 200150
  have b := seventh_terms cl (by positivity) (by positivity) (by positivity) (by positivity) (sample_due big ord h)
  rw [mul_assoc ((2 / power t 200150)^3),mul_assoc (10^36:ℝ),
    mul_assoc ((2 / power t 200150)^4),mul_right_comm (10^36*power t 140000),
    mul_assoc (10^36:ℝ)] at b
  exact b

end Sketch
end BGT.Gap.Power.Rotations
