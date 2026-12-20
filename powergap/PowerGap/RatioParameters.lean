/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioAlternative

/-! Separate the inner rotation scale from the analytic one. The larger dyadic base is chosen from the radius. It need not be known to within a fixed power of the rotation base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

theorem two_high : log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem two_pos : 0 < log 2 := Real.log_pos (by norm_num)

theorem polynomial (p : 100 ≤ e) : 1000000*e^8 ≤ 2^e := by
  let n := e/100
  have a : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have b : e ≤ 2^(7+n) := by
    rw [pow_add]
    change e ≤ 128*2^n
    unfold n at *
    omega
  refine (Nat.mul_le_mul (by decide : 1000000 ≤ 2^20) (Nat.pow_le_pow_left b 8)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold n
  omega

structure Parameters (R m k e L j : ℕ) (H : ℝ) : Prop where
  rad : 0 < R
  init : 100 ≤ m
  pos : 0 < k
  small : k ≤ m^2
  far : 10000000*m ≤ e
  radix : L = 2^e
  low : 1000000000*log L ≤ log R
  high : log R ≤ 1000000001*log L
  lower : 10^7*log R ≤ H
  upper : H < ((m*k:ℕ):ℝ)*log 2
  trace : H ≤ j*(998800000*log L)
  rank : j*(998800000*log L) ≤ H+998800000*log L

theorem parameters (pos : 0 < R) (init : 100 ≤ m)
    (kp : 0 < k) (small : k ≤ m^2) (lim : 10^6*(m:ℝ)*10^10 ≤ log R)
    (lower : 10^7*log R ≤ H) (upper : H < log (((2^m)^k:ℕ):ℝ)) :
    ∃ e L j, Parameters R m k e L j H := by
  have a : 0 < (1000000000:ℝ)*log 2 := by have := two_pos; positivity
  let v := log R / (1000000000*log 2)
  let e := ⌊v⌋₊
  let L : ℕ := 2^e
  have high : 10000000*m ≤ e := by
    apply Nat.le_floor
    unfold v
    apply (le_div_iff₀ a).mpr
    push_cast
    linarith only [lim,Nat.cast_nonneg (α := ℝ) m,
      mul_le_mul_of_nonneg_left two_high (Nat.cast_nonneg (α := ℝ) m)]
  have u : 0 ≤ log R := Real.log_natCast_nonneg _
  have ge : 0 ≤ v := div_nonneg u a.le
  have lo := (le_div_iff₀ a).mp (show (e:ℝ) ≤ v from Nat.floor_le ge)
  have hi := (div_lt_iff₀ a).mp (show v < (e:ℝ)+1 from Nat.lt_floor_add_one v)
  have e' : 1000000000 ≤ (e:ℝ) := by exact_mod_cast (by omega : 1000000000 ≤ e)
  have el : log L = e*log 2 := log_power e
  have p : 0 < log L := by rw [el]; exact mul_pos (by linarith) two_pos
  let t := 998800000*log L
  have tp : 0 < t := by unfold t; positivity
  let j := ⌈H/t⌉₊
  refine ⟨e,L,j,pos,init,kp,small,high,rfl,?_,?_,lower,?_,?_,?_⟩
  · rw [el]; linarith only [lo]
  · rw [el]; linarith only [hi,mul_le_mul_of_nonneg_right e' two_pos.le]
  · rw [← log_power,pow_mul]
    exact upper
  · exact (div_le_iff₀ tp).mp (Nat.le_ceil _)
  have hp : 0 ≤ H := by linarith only [u,lower]
  have b : (j:ℝ) < H/t+1 := Nat.ceil_lt_add_one (div_nonneg hp tp.le)
  rw [← sub_lt_iff_lt_add] at b
  have y := (lt_div_iff₀ tp).mp b
  change (j:ℝ)*t ≤ H+t
  linarith only [y]

end BGT.Gap.Power.Ratio
