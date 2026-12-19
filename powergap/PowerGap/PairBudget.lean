/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpectralPeak

/-! Quantitative bounds for the two-slot covariance. The pairing error from an exceptional row space is smaller than the chosen spectral threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t i h k j m d : ℕ} {x β : ℝ}

def threshold (t : ℕ) : ℝ := (↑(t^100750:ℕ):ℝ)⁻¹

theorem threshold_pos (big : 600001 ≤ t) : 0 < threshold t := by
  have tp : 0 < t := by omega
  unfold threshold
  positivity

theorem threshold_small (big : 600001 ≤ t) : threshold t ≤ 1 := by
  have tp : 1 ≤ t := by omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (one_le_pow₀ tp : 1 ≤ t^100750))

theorem polynomial_le_tower (big : 600001 ≤ t) (l : k ≤ 10000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 10000000 ≤ (600001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem pair_rank (big : 600001 ≤ t) (dim : t^215398 ≤ d) :
    4*(8*t^199100) ≤ d := by
  have p : 0 < t := by omega
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' t 199100).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans dim))

def rootThreshold (t : ℕ) : ℝ := (↑(t^50375:ℕ):ℝ)⁻¹

theorem rootThreshold_sq (t : ℕ) : rootThreshold t ^ 2 = threshold t := by
  unfold rootThreshold threshold
  rw [inv_pow,← Nat.cast_pow,← pow_mul]

theorem rootThreshold_fit (big : 600001 ≤ t) : threshold t ≤ rootThreshold t := by
  have tp : 0 < t := by omega
  unfold rootThreshold threshold
  exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right tp (by decide)))

theorem pair_loss (big : 600001 ≤ t) (dim : t^300000 ≤ d)
    (flat : (d:ℝ)*β^2 ≤ 10) :
    4*(√(↑(8*t^199100:ℕ):ℝ)*β) ≤ rootThreshold t/2 := by
  have tp : 1 ≤ t := by omega
  let u : ℝ := ↑(t^50375:ℕ)
  have up : 0 < u := by unfold u; positivity
  have small : (8:ℝ)^2*↑(8*t^199100:ℕ)*u^2*10 ≤ (d:ℝ) := by
    have q : (8:ℕ)^2*(8*t^199100)*(t^50375)^2*10 ≤ d := by
      calc
        _ = 5120*(t^199100*(t^50375)^2) := by
          rw [← mul_assoc,mul_comm _ 10,← mul_assoc,← mul_assoc,← mul_assoc 5120,
            show 10*(8^2*8) = (5120:ℕ) by decide]
        _ ≤ t*(t^199100*(t^50375)^2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [← pow_mul,← pow_add,← pow_succ']
          exact (Nat.pow_le_pow_right tp (by decide)).trans dim
    unfold u
    exact_mod_cast q
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by positivity : 0 < t^300000).trans_le dim
  have e : ((8:ℝ)^2*↑(8*t^199100:ℕ)*u^2)*β^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ dp
    rw [mul_assoc,mul_comm (β^2),one_mul]
    exact (mul_le_mul_of_nonneg_left flat (by positivity)).trans small
  apply le_of_sq_le_sq _ (by unfold rootThreshold; positivity)
  change _ ≤ (u⁻¹/2)^2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [e]

theorem pair_tail (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    √(d:ℝ)*(4*(tower t 4)⁻¹) ≤ threshold t/2 := by
  have tp : 1 ≤ t := by omega
  have q : 8*t^300000*t^100750 ≤ t^400751 := by
    rw [mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans_eq (pow_succ' _ _).symm
  have hm : (8:ℝ)*↑(t^300000:ℕ)*↑(t^100750:ℕ) ≤ tower t 4 :=
    le_trans (by exact_mod_cast q) (polynomial_le_tower big (by decide) 4 (by decide))
  have r : √(d:ℝ) ≤ (↑(t^300000:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast dim.trans (le_self_pow₀ (one_le_pow₀ tp) (by decide : 2 ≠ 0))
  have p := tower_pos t 4
  unfold threshold
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (↑(t^100750:ℕ):ℝ))]

theorem pair_margin (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    (↑(d*d:ℕ):ℝ)*(tower t 3)⁻¹ ≤ threshold t := by
  have tp : 1 ≤ t := by omega
  have q := Nat.mul_le_mul_right (t^100750) (Nat.mul_le_mul dim dim)
  rw [← pow_add,← pow_add] at q
  have p := tower_pos t 3
  unfold threshold
  rw [← div_eq_mul_inv,div_le_iff₀ p,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast q) (polynomial_le_tower big (by decide) 3 (by decide))

theorem pair_stability (big : 600001 ≤ t) (dim : d ≤ t^300000) (i h : ℕ) :
    (↑(d*d:ℕ):ℝ)^2 * (((tower t 3)⁻¹)⁻¹*(scalarTrack t i h*tower t 114150)) ≤
      scalarTrack t i h*tower t 114200 := by
  have e := (stage_δ big i).le.trans (track_base big i h)
  let M := tower t 114150
  have m : 0 < M := tower_pos _ _
  have a : (↑(d*d:ℕ):ℝ) ≤ M := by
    have x := Nat.mul_le_mul dim dim
    rw [← pow_add] at x
    exact le_trans (Nat.cast_le.mpr x) (polynomial_le_tower big (by decide) _ (by decide))
  have b : tower t 3 ≤ M := by
    simpa only [pow_one] using
      (tower_raise big (by decide : 3 < 114150) (by omega : 1 ≤ t))
  rw [inv_inv]
  calc
    _ ≤ M^2*(M*(scalarTrack t i h*M)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a 2) (mul_le_mul_of_nonneg_right b
        (mul_nonneg e m.le)) (mul_nonneg (tower_pos _ _).le (mul_nonneg e m.le)) (sq_nonneg _)
    _ = scalarTrack t i h * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

end BGT.Gap.Power.Rotations
