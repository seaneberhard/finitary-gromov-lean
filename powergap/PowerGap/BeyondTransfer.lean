/- Growth project. Local estimates with k ≤ m⁴, adapted from PowerGap.Ratio.
   The projected dimension need only be polynomial in e.
   Apache-2.0. -/
module
public import PowerGap.RatioComplete
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import GrowthGap.GapSelection
public import GrowthGap.RelativeImage
public import GrowthGap.SolvableLayers
public import Mathlib.Data.Finset.Preimage
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import PowerGap.Witness

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioParameters.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

theorem polynomial_ten (p : 100 ≤ e) : 1000000*e^10 ≤ 2^e := by
  let n := e/100
  have a : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have b : e ≤ 2^(7+n) := by
    rw [pow_add]
    change e ≤ 128*2^n
    unfold n at *
    omega
  refine (Nat.mul_le_mul (by decide : 1000000 ≤ 2^20) (Nat.pow_le_pow_left b 10)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold n
  omega

structure ExtendedParameters (R m k e L j : ℕ) (H : ℝ) : Prop where
  rad : 0 < R
  init : 100 ≤ m
  pos : 0 < k
  small : k ≤ m^4
  far : 10000000*m ≤ e
  radix : L = 2^e
  low : 1000000000*log L ≤ log R
  high : log R ≤ 1000000001*log L
  lower : 10^7*log R ≤ H
  upper : H < ((m*k:ℕ):ℝ)*log 2
  trace : H ≤ j*(998800000*log L)
  rank : j*(998800000*log L) ≤ H+998800000*log L

theorem extended_parameters (pos : 0 < R) (init : 100 ≤ m)
    (kp : 0 < k) (small : k ≤ m^4) (lim : 10^6*(m:ℝ)*10^10 ≤ log R)
    (lower : 10^7*log R ≤ H) (upper : H < log (((2^m)^k:ℕ):ℝ)) :
    ∃ e L j, ExtendedParameters R m k e L j H := by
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
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioCharge.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem high_e : 100 ≤ e := by have := h.far; have := h.init; omega
theorem me : m ≤ e := by have := h.far; omega
theorem poly : 1000000*e^10 ≤ L := by rw [h.radix]; exact polynomial_ten h.high_e
theorem big : 100 ≤ L := by
  have u := h.high_e
  have := h.poly
  have := Nat.le_self_pow (by decide : 10 ≠ 0) e
  omega

theorem lp : 0 < L := Nat.zero_lt_of_lt h.big
theorem cast : 100 ≤ (L:ℝ) := by exact_mod_cast h.big
theorem logp : 0 < log L := Real.log_pos (by linarith only [h.cast])
theorem logeq : log L = e*log 2 := by rw [h.radix,log_power]
theorem logle : log L ≤ e := by
  rw [h.logeq]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) two_high

theorem enough : 10^16*log L ≤ H := by
  linarith only [h.low,h.lower]

theorem hp : 0 < H := lt_of_lt_of_le (mul_pos (by norm_num) h.logp) h.enough

theorem jp : 0 < j := by
  have t := h.trace
  by_contra! bad
  rw [show j = 0 by omega,Nat.cast_zero,zero_mul] at t
  exact h.hp.not_ge t

theorem dimension : ((2*j+4:ℕ):ℝ) * log L ≤ (201/100)*H/1000000000 := by
  push_cast
  linarith only [h.rank,h.enough,h.logp]

theorem cap : H ≤ (k:ℝ)*log L := by
  have l : (m:ℝ) ≤ e := by exact_mod_cast h.me
  rw [h.logeq]
  have z := h.upper
  rw [Nat.cast_mul] at z
  exact z.le.trans (by rw [mul_comm (m:ℝ),mul_assoc]; gcongr)

theorem dk : 2*j+4 ≤ k := by
  have z : ((2*j+4:ℕ):ℝ) ≤ k := le_of_mul_le_mul_right
    (h.dimension.trans (by linarith only [h.hp,h.cap])) h.logp
  exact_mod_cast z

theorem dense : ((e*4003*(2*j+4):ℕ):ℝ)*log 2 ≤ 8050/1000000000*H := by
  have c := h.dimension
  rw [h.logeq] at c
  push_cast at c ⊢
  linarith only [h.hp,c]

theorem aux : 2*j+4 ≤ e^4 := h.dk.trans (h.small.trans (Nat.pow_le_pow_left h.me _))

theorem dsmall : 2*j+4 ≤ L := by
  have u := Nat.pow_le_pow_right (by have := h.high_e; omega : 0 < e) (by decide : 4 ≤ 10)
  have := h.poly
  have := h.aux
  omega

theorem words : m*k ≤ e^5 := by
  rw [pow_succ']
  exact Nat.mul_le_mul h.me (h.small.trans (Nat.pow_le_pow_left h.me 4))

theorem hsmall : H ≤ ((e^5:ℕ):ℝ) :=
  h.upper.le.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) two_high).trans
    (Nat.cast_le.mpr h.words))

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioPolynomial.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem epos : 0 < e := Nat.zero_lt_of_lt h.high_e

theorem num (i : ℕ) (le : i ≤ 10) : e^i ≤ e^10 := Nat.pow_le_pow_right h.epos le

theorem init_size : 2*(m*k)+1 ≤ L := by
  have := h.words.trans (h.num 5 (by decide))
  have := Nat.le_self_pow (by decide : 10 ≠ 0) e
  have := h.poly
  have := h.high_e
  omega

theorem thick (s : r ≤ 2*(m*k)) : (r:ℝ)^2*128 ≤ L := by
  have a : r^2 ≤ 4*e^10 := by
    have c := Nat.pow_le_pow_left (s.trans (Nat.mul_le_mul_left 2 h.words)) 2
    rw [mul_pow,← pow_mul] at c
    exact c.trans (Nat.mul_le_mul_left 4 (h.num _ (by decide)))
  exact_mod_cast (show r^2*128 ≤ L by have := h.poly; omega)

theorem fine_size : m*k + (e*8400*(2*j+4) + e*8400*(2*j+4)^2) ≤ L := by
  have a : e*8400*(2*j+4) ≤ 8400*e^10 := by
    refine (Nat.mul_le_mul_left _ h.aux).trans ?_
    rw [mul_comm e, mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_left _ (h.num _ (by decide))
  have b : e*8400*(2*j+4)^2 ≤ 8400*e^10 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.aux 2)).trans ?_
    rw [mul_comm e,mul_assoc,← pow_mul,← pow_succ']
    exact Nat.mul_le_mul_left _ (h.num _ (by decide))
  have := h.words.trans (h.num 5 (by decide))
  have := h.poly
  omega

theorem hj : j+1 ≤ e^4 := by have := h.aux; omega

theorem linear_cost : 2*H+6*((j+1:ℕ):ℝ)*log L ≤ L := by
  have cap := Nat.mul_le_mul_right e h.hj
  rw [← pow_succ] at cap
  have b : ((j+1:ℕ):ℝ)*log L ≤ ((e^5:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left h.logle (Nat.cast_nonneg _)).trans (by exact_mod_cast cap)
  have u : 8*((e^5:ℕ):ℝ) ≤ L := by
    exact_mod_cast (show 8*e^5 ≤ L by have := h.num 5 (by decide); have := h.poly; omega)
  linarith only [h.hsmall,b,u]

theorem hle : H ≤ L := h.hsmall.trans (Nat.cast_le.mpr (by
  have := h.num 5 (by decide); have := h.poly; omega))

theorem jb : 64 ≤ 2^m :=
  Nat.pow_le_pow_right (n := 2) (by decide) (by have := h.init; omega : 6 ≤ m)

theorem jl : 2^m ≤ L := by
  rw [h.radix]
  exact Nat.pow_le_pow_right (by decide) h.me

theorem inner : 2*(2^m)^5021*2^m+2*(2^m)^5021*2^m ≤ L := by
  rw [h.radix,← two_mul,← mul_assoc,← mul_assoc]
  change 2^2*(2^m)^5021*2^m ≤ _
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.far; have := h.init; omega)

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioDepth.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem scale : L ≤ L^200 := by
  exact (pow_one L).symm.le.trans (Nat.pow_le_pow_right h.lp (by decide))
theorem times : 1000000*e ≤ L :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans h.poly

theorem tower : TowerRoom (L^200) L L (e*10) := by
  have b := h.big
  have q := h.scale
  have p := h.lp
  have many := h.times
  refine ⟨by omega,?_,?_,?_⟩
  · have u : 8^(e*10) = L^30 := by
      rw [h.radix,← pow_mul]
      change (2^3)^(e*10) = _
      rw [← pow_mul,show 3*(e*10) = e*30 by omega]
    rw [pow_succ,u]
    calc
      _ = 24*L^31 := by ring
      _ ≤ L*L^31 := Nat.mul_le_mul_right _ (by omega)
      _ = L^32 := (pow_succ' _ _).symm
      _ ≤ L^200 := Nat.pow_le_pow_right p (by decide)
  · refine (Nat.mul_le_mul_right _ (by omega : e*10+2 ≤ L)).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right p (by decide)
  have u : 2^e ≤ 2^(e*10) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← h.radix] at u
  rw [h.radix,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioRadius.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem within : L^1000000000 ≤ R := by
  have p := h.lp
  have a := h.rad
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_pow,log_pow]
  exact_mod_cast h.low

theorem room (short : r ≤ L) : r*(16*L^999999997) ≤ R/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine le_trans ?_ h.within
  have b : 32*r ≤ L^3 := by
    have p := h.big
    have q := Nat.pow_le_pow_right h.lp (by decide : 2 ≤ 3)
    have a : 32*r ≤ L*L := Nat.mul_le_mul (by omega) short
    rw [← sq] at a
    exact a.trans q
  calc
    _ = (32*r)*L^999999997 := by ring
    _ ≤ L^3*L^999999997 := Nat.mul_le_mul_right _ b
    _ = _ := by rw [← pow_add]

theorem spin_room (short : r ≤ L) : r*((2*L+L^200)*L+L^200) ≤ R := by
  have b := Nat.le_self_pow (by decide : 200 ≠ 0) L
  have c := Nat.le_mul_of_pos_right (L^200) h.lp
  have a : (2*L+L^200)*L+L^200 ≤ 4*(L^200*L) := by
    nlinarith only [c,Nat.mul_le_mul_right L b]
  have t : 4 ≤ L := by have := h.big; omega
  refine (Nat.mul_le_mul short a).trans ?_
  refine (Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ t)).trans ?_
  rw [← pow_succ,← pow_succ',← pow_succ']
  refine le_trans ?_ h.within
  apply Nat.pow_le_pow_right h.lp; omega

theorem comparison : 8*(L:ℝ)^2 ≤ √R := by
  have p : (L:ℝ)^6 ≤ R := by
    have a : L^6 ≤ R := by
      refine le_trans ?_ h.within
      apply Nat.pow_le_pow_right h.lp; omega
    exact_mod_cast a
  apply Real.le_sqrt_of_sq_le
  have a : 64 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  calc
    _ = 64*(L:ℝ)^4 := by ring
    _ ≤ (L:ℝ)^2 * (L:ℝ)^4 := mul_le_mul_of_nonneg_right a (by positivity)
    _ = (L:ℝ)^6 := by ring
    _ ≤ _ := p

theorem radius (short : r ≤ L) : ((r*L:ℕ):ℝ) ≤ √R/2 := by
  have u : ((r*L:ℕ):ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast (show r*L ≤ L^2 by
    rw [sq]; exact Nat.mul_le_mul_right _ short)
  linarith only [u,h.comparison,sq_nonneg (L:ℝ)]

theorem volume : H+L*log 2 ≤ √R/4 := by
  nlinarith only [h.hle,h.cast,h.comparison,
    mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) L) two_high]

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioTraceCost.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem one : 1 ≤ (L:ℝ) := by linarith only [h.cast]
theorem posL : 0 < (L:ℝ) := by exact_mod_cast h.lp

theorem trace_price :
    log (62+(j:ℝ)*((L:ℝ)^4)^(j+1)) ≤ 6*((j+1:ℕ):ℝ)*log L := by
  have jl : (j:ℝ) ≤ L := by exact_mod_cast (by have := h.dsmall; omega : j ≤ L)
  have lp := h.posL
  have a : 62+(j:ℝ) ≤ (L:ℝ)^2 := by nlinarith only [jl,h.cast]
  have t := one_le_pow₀ (one_le_pow₀ h.one (n := 4)) (n := j+1)
  have b : 62+(j:ℝ)*((L:ℝ)^4)^(j+1) ≤ (L:ℝ)^2*((L:ℝ)^4)^(j+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ ((L:ℝ)^4)^(j+1)))
    linarith only [t]
  refine (log_le_log (by positivity) b).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith only [h.logp,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h.logp.le]

theorem test_high :
    (exp H)^2*(62+(j:ℝ)*((L:ℝ)^4)^(j+1)) ≤ exp L := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,Nat.cast_ofNat]
  exact (add_le_add_right h.trace_price _).trans h.linear_cost

theorem test_low :
    2*exp H*(62+(j:ℝ)*((L:ℝ)^4)^(j+1)) <
      ((2*((L:ℝ)^998900000)⁻¹)^(j+1))⁻¹ := by
  have p := h.posL
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_inv,log_pow,log_mul (by positivity) (by positivity),log_inv,log_pow]
  have b := h.trace_price
  have a : log 2 ≤ log L := log_le_log (by norm_num) (by linarith only [h.cast])
  push_cast at b ⊢
  linarith only [h.trace,h.logp,a,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h.logp.le,b]

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioRestartCost.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem long : 4*exp (increase*log R) ≤ ((L^1000003970:ℕ):ℝ) := by
  have p := h.lp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,Nat.cast_pow,log_pow]
  have a : log 4 ≤ log L := log_le_log (by norm_num) (by linarith only [h.cast])
  unfold increase
  push_cast
  linarith only [a,h.high,h.logp]

theorem return_cost :
    2*((2*L^1000003970+1:ℕ):ℝ)*((L:ℝ)^4000)⁻¹*((L:ℝ)^999999980)⁻¹ < 1 := by
  have p := h.posL
  push_cast
  have a := one_le_pow₀ h.one (n := 1000003970)
  have b : 6 < (L:ℝ)^10 := by
    have l := le_self_pow₀ h.one (by decide : 10 ≠ 0)
    linarith only [l,h.cast]
  rw [mul_assoc,← mul_inv,← pow_add,← div_eq_mul_inv,div_lt_one (by positivity)]
  rw [show 4000+999999980 = 1000003970+10 by decide,pow_add]
  linarith only [a,mul_lt_mul_of_pos_left b (by positivity : 0 < (L:ℝ)^1000003970)]

theorem net (n : ℕ) (k : ℕ) (eq : n = k+2) :
    4*(L:ℝ)+((L:ℝ)^k)⁻¹ ≤ 2^(e*n)*((L:ℝ)^k)⁻¹ := by
  have p := h.posL
  have c : (2:ℝ)^e = L := by exact_mod_cast h.radix.symm
  rw [pow_mul,c,eq,pow_add,mul_comm ((L:ℝ)^k),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  have b := inv_le_one_of_one_le₀ (one_le_pow₀ h.one (n := k))
  nlinarith only [b,h.cast]

theorem fine :
    4*(L:ℝ)+(((L^200:ℕ):ℝ)^40)⁻¹ ≤ 2^(e*8400)*(((L^200:ℕ):ℝ)^40)⁻¹ := by
  rw [Nat.cast_pow,← pow_mul]
  apply (h.net 8002 (200*40) (by decide)).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left e (by decide))) (by positivity)

theorem tiny :
    ((L:ℝ)^4001)⁻¹ + 2*(((L^200:ℕ):ℝ)^24)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by
  have p := h.posL
  rw [Nat.cast_pow,← pow_mul]
  have a : ((L:ℝ)^(200*24))⁻¹ ≤ ((L:ℝ)^4001)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.one (by decide))
  have b : 3*((L:ℝ)^4001)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by field_simp; linarith only [h.cast]
  linarith only [a,b]

theorem tiny_last : (((L^200:ℕ):ℝ)^22)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by
  have p := h.posL
  rw [Nat.cast_pow,← pow_mul]
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.one (by decide))

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioTime.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem wave_large : 2 ≤ L^999999993 := by
  refine le_trans (by have := h.big; omega : 2 ≤ L) ?_
  apply Nat.le_self_pow; omega

theorem wave_start : 8*((L^999999993:ℕ):ℝ)^2*L ≤ ((L^999999995:ℕ):ℝ)^2 := by
  push_cast
  rw [← pow_mul,← pow_mul,mul_assoc,← pow_succ]
  have a : 8 ≤ (L:ℝ)^3 := by
    linarith only [h.cast,le_self_pow₀ h.one (by decide : 3 ≠ 0)]
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  rw [← pow_add]

theorem wave_time : m*k*L^999999995+1+L^999999993+1 ≤ L^999999997 := by
  have b : m*k*L^999999995 ≤ L^999999996 := by
    rw [pow_succ' L 999999995]
    exact Nat.mul_le_mul_right _ (by have := h.init_size; omega)
  have a : L^999999993 ≤ L^999999996 := by
    apply Nat.pow_le_pow_right h.lp; omega
  have c : 4*L^999999996 ≤ L^999999997 := by
    rw [pow_succ' L 999999996]
    exact Nat.mul_le_mul_right _ (by have := h.big; omega)
  have := h.wave_large
  omega

theorem wave_cost :
    2*((2*L^999999997+1:ℕ):ℝ) * L ≤ ((L^999999993:ℕ):ℝ)^2*((L:ℝ)^999999980)⁻¹ := by
  have p := h.posL
  push_cast
  have u := one_le_pow₀ h.one (n := 999999997)
  have b : 6 ≤ (L:ℝ)^8 := by
    linarith only [h.cast,le_self_pow₀ h.one (by decide : 8 ≠ 0)]
  calc
    _ ≤ 6*(L:ℝ)^999999997*L :=
      mul_le_mul_of_nonneg_right (by linarith only [u]) p.le
    _ ≤ (L:ℝ)^8 * (L:ℝ)^999999997 * L := by gcongr
    _ = _ := by
      rw [← pow_add,← pow_succ,← pow_mul,← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add]

theorem trace_room : 2*((L^200)^8)^512+2 ≤ L^999999997 := by
  rw [← pow_mul,← pow_mul]
  have b : 4*L^(200*(8*512)) ≤ L^999999997 := by
    refine le_trans ?_ (show L^(200*(8*512)+1) ≤ L^999999997 by
      apply Nat.pow_le_pow_right h.lp; omega)
    rw [pow_succ' L (200*(8*512))]
    exact Nat.mul_le_mul_right _ (by have := h.big; omega)
  have p := h.lp
  have a : 0 < L^(200*(8*512)) := by positivity
  omega

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioScoreCost.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem score_size : 2+(6*((L:ℝ)+1))^2 ≤ (L:ℝ)^4 := by
  have a : 6*((L:ℝ)+1) ≤ 7*L := by linarith only [h.cast]
  have b : 100 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  linarith only [pow_le_pow_left₀ (by positivity) a 2,
    mul_le_mul_of_nonneg_right b (sq_nonneg (L:ℝ)),b]

theorem fit : (L:ℝ)^4*((L:ℝ)^998900000)⁻¹ ≤ 1 := by
  have p := h.posL
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  apply pow_le_pow_right₀ h.one; omega

theorem drift : ((L:ℝ)^999999980)⁻¹ ≤ L := by
  refine le_trans ?_ h.one
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h.one)

theorem score_time :
    8*(2*(16*((L:ℝ)+1)*((L^200:ℕ):ℝ))*
      ((2*((L^200)^8)^512+1:ℕ):ℝ)*(8*((L:ℝ)+1)*((L:ℝ)^999999980)⁻¹)) ≤
      (((((L^200)^8)^18:ℕ):ℝ))⁻¹*((L:ℝ)^998900000)⁻¹ := by
  have p := h.posL
  push_cast
  have a : 8 ≤ (L:ℝ)^1 := by rw [pow_one]; linarith only [h.cast]
  have b : 2 ≤ (L:ℝ)^1 := by linarith only [a]
  have c : 16 ≤ (L:ℝ)^1 := by rw [pow_one]; linarith only [h.cast]
  have d : (L:ℝ)+1 ≤ (L:ℝ)^2 := by nlinarith only [h.cast]
  have w : 2*(((L:ℝ)^200)^8)^512+1 ≤ (L:ℝ)^819201 := by
    rw [← pow_mul,← pow_mul]
    change 2*(L:ℝ)^819200+1 ≤ _
    have u := one_le_pow₀ h.one (n := 819200)
    rw [pow_succ' (L:ℝ) 819200]
    nlinarith only [u,h.cast]
  calc
    _ ≤ (L:ℝ)^1 * ((L:ℝ)^1*((L:ℝ)^1*(L:ℝ)^2*(L:ℝ)^200)*(L:ℝ)^819201*
        ((L:ℝ)^1*(L:ℝ)^2*((L:ℝ)^999999980)⁻¹)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc _ _ (((L:ℝ)^999999980)⁻¹),← mul_assoc _ _ (((L:ℝ)^999999980)⁻¹)]
      simp only [← pow_add,← pow_mul,← mul_inv]
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      apply pow_le_pow_right₀ h.one; norm_num

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioWindow.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)

include h

theorem cap_bit (s : Alphabet S) (b : mass S R ≤ H) :
    (S^R).card < 2^(m*k)*S.card := by
  have t := (mass_iff s (v := H-100)).mp (by linarith only [b] : mass S R ≤ 100+(H-100))
  have strict : exp (H-100) < ((2^(m*k):ℕ):ℝ) := by
    apply (lt_log_iff_exp_lt (by positivity)).mp
    rw [log_power]
    linarith only [h.upper]
  have a := t.trans_lt (mul_lt_mul_of_pos_right strict (pos_size s))
  exact_mod_cast a

theorem overlap (s : Alphabet S) (b : mass S R ≤ H) :
    ∃ r ≤ 2*(m*k), ∃ P, Overlap S r P := by
  have le : L ≤ R := by
    refine le_trans ?_ h.within
    apply Nat.le_self_pow; omega
  exact short_overlap s ((card_le_card
    (pow_subset_pow_right s.unit (h.init_size.trans le))).trans_lt (h.cap_bit s b))

omit h in
theorem cap_test (v : Overlap S r P) (b : mass S R ≤ H) (len : r*N ≤ R) :
    ((P.dom^N).card:ℝ) ≤ P.dom.card * exp H := by
  have vol : ((S^R).card:ℝ) ≤ exp H * S.card :=
    (mass_iff v.letters).mp (by linarith only [b])
  have up := (Nat.cast_le.mpr (card_le_card (power_sub v len)) :
    ((P.dom^N).card:ℝ) ≤ (S^R).card)
  rw [mul_comm]
  exact (up.trans vol).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card v.sub)) (exp_pos _).le)

theorem cap_wave (v : Overlap S r P) (b : mass S R ≤ H) (len : r*N ≤ R) :
    (P.dom^N).card < 2^(m*k)*P.dom.card :=
  ((card_le_card (power_sub v len)).trans_lt (h.cap_bit v.letters b)).trans_le
    (Nat.mul_le_mul_left _ (card_le_card v.sub))

omit h in
theorem out (v : Overlap S r P) (span : r*(2*N) ≤ R/2)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ x ∈ P.dom^(2*N+1), x ∉ P.dom^(2*N) := by
  obtain ⟨x,hx,miss⟩ := esc
  apply Finset.not_subset.mp
  intro stable
  exact miss (power_sub v span
    (Squared.stable_ball v.alpha stable x (gen_mono v.sub (word hx))))

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioEstimate.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)

include h

theorem base_room (p : r ≤ L) : r*(2*L^999999997) ≤ R/2 :=
  (Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16))).trans (h.room p)

theorem estimate (o : Overlap S r P) (p : r ≤ 2*(m*k)) (b : mass S R ≤ H)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ W : Window P ↥(Space P (L^999999997)) (L^999999997),
      Nonempty (Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)) := by
  have lp := h.lp
  have pl : r ≤ L := by have := h.init_size; omega
  have t := h.room pl
  have a : r*(16*L^999999997) ≤ R := t.trans (by omega)
  have l : r*L^999999997 ≤ R := by
    refine le_trans ?_ a
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
  have np : 0 < L^999999997 := by positivity
  obtain ⟨W⟩ := window_exists (P := P) o.alpha.unit o.alpha.inv np
  have wave := o.gain W (h.thick p) h.one h.wave_large (out o (h.base_room pl) esc)
    (by positivity : 0 < L^999999995) h.wave_start h.wave_time (h.cap_wave o b l) h.wave_cost
  obtain ⟨F⟩ := wave
  have dim : Fintype.card ↥(P.dom^(16*L^999999997)) ≤ (Space P (L^999999997)).card :=
    by rw [Fintype.card_coe]; exact le_rfl
  have pr := h.posL
  refine ⟨W,Frame.from_tests F o pr.le h.drift (Nat.cast_le.mpr h.scale)
    (by have := h.scale; have := h.big; omega) (h.thick p) h.trace_room
    (h.dsmall.trans h.scale) h.score_time h.score_size (by positivity) h.fit h.jp
    dim (cap_test o b a) h.test_high h.test_low⟩

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioBallReturn.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)

open Wave
include h

theorem wide_cost : m*k + e*4003*(2*j+4) ≤ L := by
  have a := Nat.mul_le_mul_right (2*j+4) (Nat.mul_le_mul_left e (by decide : 4003 ≤ 8400))
  exact (Nat.add_le_add_left (a.trans (Nat.le_add_right _ _)) (m*k)).trans h.fine_size

theorem ball_return (s : Alphabet S) (b : mass S R ≤ H)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ E : Finset G, Alphabet E ∧ E^(L^1000003970) ⊆ S^(R/2) ∧
      (S^R).card < 2^L*E.card ∧ mass E (L^1000003970) ≤ (1+allowance)*H := by
  obtain ⟨r,rp,P,o⟩ := h.overlap s b
  obtain ⟨W,⟨V⟩⟩ := h.estimate o rp b esc
  have pl : r ≤ L := by have := h.init_size; omega
  have lp := h.posL
  obtain ⟨E,alph,sub,sz,disp⟩ := V.wide (by positivity) (h.net 4003 4001 (by decide))
  have price := (log_dense s alph ((card_le_card o.sub).trans sz)).trans
    (add_le_add_right h.dense _)
  have within : E ⊆ P.dom^(2*L^999999997) := sub.trans
    (pow_subset_pow_right W.unit (Nat.le_mul_of_pos_right _ (pow_pos h.lp _)))
  have energy : ((L^1000003970:ℕ):ℝ)*((L:ℝ)^4000)⁻¹ < len V.F.v := by
    by_contra! bad
    have z : ((L^1000003970:ℕ):ℝ) ≤ ((2*L^1000003970+1:ℕ):ℝ) :=
      Nat.cast_le.mpr (by omega)
    have u := bad.trans (mul_le_mul_of_nonneg_right z (by positivity))
    linarith only [V.F.norm_lower,h.return_cost,mul_le_mul_of_nonneg_right u V.O.dp]
  have back := (V.F.return_ball within (by positivity) (fun g hg =>
    (disp g hg).trans h.tiny) energy).trans (power_sub o (h.base_room pl))
  refine ⟨E,alph,back,log_dense_power o sz (h.cap_bit s b) h.wide_cost,?_⟩
  have v : Power.volume E (L^1000003970) ≤ Power.volume S R :=
    log_le_log (pos_ball alph _) (Nat.cast_le.mpr (card_le_card
      (back.trans (pow_subset_pow_right s.unit (by omega : R/2 ≤ R)))))
  unfold mass at b ⊢
  unfold allowance
  linarith only [b,v,price]

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioOrderRoom.
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem fit_orders {o : ℕ} (orders : o^3 ≤ R^2) :
    witness R*o*(L+1)+R/2 ≤ R := by
  have f : L^10 ≤ R := by
    refine le_trans ?_ h.within
    apply Nat.pow_le_pow_right h.lp; omega
  obtain ⟨low,high⟩ := ten_bound h.big f
  exact diameter_room (h.big.trans low) low high orders

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioOrderScale.
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

open Fractional

theorem weight_count_four {M i : ℕ} (hi : 100 ≤ M) (hv : v ≤ 4) :
    weight v i ≤ level M i ^ 4 := by
  have a := (Fractional.low v i).trans (rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10000)) hv)
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast] at a
  have h : weight v i ≤ ((10000:ℕ)^i)^4 := by exact_mod_cast a
  exact h.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) 4)

theorem order_parameters_five (p : 51/25 ≤ α) (up : α ≤ 5)
    (cp : 0 < c) (cost : c ≤ price 100 α (10^10))
    (dp : 2 ≤ D) (big : orderStart c ≤ log D) :
    ∃ m k e L j, ExtendedParameters D m k e L j (c*(log D)^α) := by
  have lo := (le_max_left _ _).trans big
  have hi := (le_max_right _ _).trans big
  have logD := (le_max_left _ _).trans hi
  have pos : 0 ≤ log D := by linarith
  have floor := (div_le_iff₀ cp).mp ((le_max_right _ _).trans hi)
  have pay : 10^7*log D ≤ c*(log D)^α := by
    have f : (log D)^2 ≤ (log D)^α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le logD (by push_cast; linarith)
    linarith only [mul_le_mul_of_nonneg_left f cp.le,mul_le_mul_of_nonneg_right floor pos]
  have vp : 0 ≤ α-1 := by linarith
  obtain ⟨i,l,u⟩ := select_scale (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
    vp pos lo le_rfl
  rw [show 1+(α-1) = α by ring] at u
  have h := (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg pos α)).trans_lt u
  exact ⟨level 100 i,weight (α-1) i,extended_parameters (by omega) (level_high i le_rfl)
    (Fractional.positive vp i) (weight_count_four le_rfl (by linarith)) l pay h⟩
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioOrderInduction.
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

set_option exponentiation.threshold 25000000

theorem order_cover_five {c₀ : ℝ} (full : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 5)
    (cp : 0 < c) (small : c ≤ c₀) (cost : c ≤ price 100 α (10^10))
    (op : 0 < o) (s : Alphabet S) (dp : 2 ≤ D) (big : orderStart c ≤ log D)
    (size : mass S D ≤ c*(log D)^α)
    (ord : ShortOrders (S^D) o) (lim : o^3 ≤ D^2) : ∀ x ∈ gen S, x ∈ S^D := by
  induction eq : (S^D).card using Nat.strong_induction_on generalizing S D with
  | ind n ih =>
    by_cases miss : ∀ x ∈ gen S, x ∈ S^(D/2)
    · exact fun x hx => s.pad (miss x hx) (by omega)
    have esc : ∃ x ∈ S^(D/2+1), x ∉ S^(D/2) :=
      Finset.not_subset.mp fun h => miss (Squared.stable_ball s h)
    obtain ⟨m,k,e,L,j,h⟩ := order_parameters_five p up cp cost dp big
    obtain ⟨E,alph,back,num,cap⟩ := h.ball_return s size esc
    obtain ⟨ld,price⟩ := order_long p cp dp h.long
    have sub := back.trans (pow_subset_pow_right s.unit (by omega : D/2 ≤ D))
    have lt := (card_le_card back).trans_lt (strict_card s (by omega : D/2 < D) miss)
    have growth := log_le_log (by exact_mod_cast (by omega : 0 < D)) (Nat.cast_le.mpr ld)
    have lower := ih _ (lt.trans_eq eq) alph (dp.trans ld) (big.trans growth)
      (cap.trans price) (fun x hx => ord x (sub hx)) (lim.trans (Nat.pow_le_pow_left ld 2)) rfl
    have bound : rel S D ≤ c₀*(log D)^α := by
      rw [mass_eq s] at size
      rw [rel,Nat.floor_natCast]
      apply le_trans _ (mul_le_mul_of_nonneg_right small (rpow_nonneg (log_natCast_nonneg D) α))
      linarith only [size]
    have chain := (full (by linarith : 0 < α) le_rfl (by exact_mod_cast dp) S s bound).chain
    have fit := h.fit_orders lim
    have a : witness D ≤ D :=
      (Nat.le_mul_of_pos_right _ op).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans
        ((Nat.le_add_right _ _).trans fit))
    exact relative_diameter s chain (fun x hx => ord x (s.pad hx a)) op fit num
      (fun x hx => back (lower x hx))
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioOrderLarge.
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

theorem Full.returns_five {c₀ : ℝ} (h : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 5)
    (cp : 0 < c) (small : c ≤ c₀) (cost : c ≤ price 100 α (10^10)) :
    ∃ a > 0, ∀ᶠ R : ℝ in atTop, OrderTest α a R := by
  let a := c*(1/20:ℝ)^α/2
  have ap : 0 < a := by unfold a; positivity
  have hp : 0 < α := by linarith
  refine ⟨a,ap,?_⟩
  have large := ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (100/a))
  filter_upwards [large,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (20*orderStart c))),
    fresh_room (by norm_num : (0:ℝ) < 1/10) (by norm_num : (3:ℝ)/32 < 1/10),
    eventually_ge_atTop (2:ℝ)] with R lg logR room hr
  change 100/a ≤ (log R)^α at lg
  have lo := (le_max_left _ _).trans logR
  have hi := (le_max_right _ _).trans logR
  have nn : 0 ≤ log R := by linarith
  have spare : 100 ≤ a*(log R)^α := by
    rw [mul_comm]
    exact (div_le_iff₀ ap).mp lg
  intro β _ le K _ _ X s cap D o range ord
  obtain ⟨low,lim⟩ := range.bounds hr room
  obtain ⟨q,qp,qo,_⟩ := ord 1 (one_mem_pow s.unit)
  have v : rel X R ≤ a*(log R)^α := cap.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le lo le) ap.le)
  have u : mass X D ≤ c*(log D)^α := by
    refine (mass_mono s (Nat.le_floor range.2.1)).trans ?_
    have t : (1/20:ℝ)*log R ≤ log D := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) t hp.le) cp.le)
    rw [mass_eq s,Real.mul_rpow (by norm_num) nn]
    change 100 + rel X R ≤ _
    unfold a at spare v
    linarith only [spare,v]
  exact order_cover_five h p up cp small cost (qp.trans_le qo) s range.1
    (by linarith only [low,hi]) u ord lim
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
-- Adapted from PowerGap.RatioOrderUniform.
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

theorem Full.complete_five {c₀ : ℝ} (h : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 5)
    (cp : 0 < c₀) : ∃ c > 0, Complete α c := by
  have a := price_pos (α := α) (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
  obtain ⟨b,bp,test⟩ := h.returns_five p up (lt_min cp a) (min_le_left _ _) (min_le_right _ _)
  obtain ⟨R₀,good⟩ := eventually_atTop.mp test
  obtain ⟨c,pos,le,low⟩ := trim (α := α) (lt_min cp bp) R₀
  refine ⟨c,pos,?_,?_⟩
  · intro β bp lim R hr G _ _ S s cap
    exact h bp lim hr S s (cap.trans (mul_le_mul_of_nonneg_right
      (le.trans (min_le_left _ _)) (Real.rpow_nonneg (log_nonneg (by linarith)) _)))
  intro R hr β hp lim G _ _ S s cap D o range ord
  rcases le_or_gt R₀ R with l|l
  · exact good R l hp lim S s (cap.trans (mul_le_mul_of_nonneg_right
      (le.trans (min_le_right _ _)) (Real.rpow_nonneg (log_nonneg (by linarith)) _))) range ord
  have all := small_cover s hr (cap.trans_lt (low β hp lim R hr l))
  exact fun x hx => s.pad (all x hx) range.1
end BGT.Gap.Power.Ratio
end


/- Growth project. The conjugate walk and short expressions in the derived subgroup.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.GapRelation
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
def Class (f : F → ℝ) : Prop := ∀ x y, f (x*y) = f (y*x)
def Link (f : F → ℝ) (x y : F) : Prop := ∀ a, f (x*a) = f (y*a)
def Central (f : F → ℝ) (x : F) : Prop := ∀ y, Link f (x*y) (y*x)
def Generates (s : I → F) := Subgroup.closure (Set.range s) = ⊤
def turn (x y : F) := x*y*x⁻¹

theorem refl (x : F) : Link f x x := fun _ => rfl

theorem Link.symm (h : Link f x y) : Link f y x := fun a => (h a).symm

theorem Link.trans (h : Link f x y) (g : Link f y z) : Link f x z :=
  fun a => (h a).trans (g a)

theorem Link.right (h : Link f x y) (z : F) : Link f (x*z) (y*z) := by
  intro a
  rw [mul_assoc,mul_assoc,h]

theorem Link.left (c : Class f) (h : Link f x y) (z : F) : Link f (z*x) (z*y) := by
  intro a
  rw [mul_assoc,mul_assoc,c z,c z,mul_assoc,mul_assoc,h]

theorem commute_mul (c : Class f) (h : Link f (x*y) (y*x))
    (j : Link f (x*z) (z*x)) : Link f (x*(y*z)) (y*z*x) := by
  have a := h.right z
  have b := j.left c y
  rw [mul_assoc,mul_assoc] at a
  rw [mul_assoc]
  exact a.trans b

theorem commute_inv (c : Class f) (h : Link f (x*y) (y*x)) :
    Link f (x*y⁻¹) (y⁻¹*x) := by
  have a := (h.left c y⁻¹).right y⁻¹
  rw [show y⁻¹*(x*y)*y⁻¹ = y⁻¹*x by group,
    show y⁻¹*(y*x)*y⁻¹ = x*y⁻¹ by group] at a
  exact a.symm

theorem Link.central (c : Class f) (e : Link f x 1) : Central f x := by
  intro y
  have a := e.right y
  have b := e.left c y
  rw [one_mul] at a
  rw [mul_one] at b
  exact a.trans b.symm
end Growth.GapRelation
end
@[expose] public noncomputable section
namespace Growth.GapRelation
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
theorem turn_product (a x y : F) : turn a (x*y) = turn a x * turn a y := by
  unfold turn; group

theorem turn_inverse (a x : F) : turn a x⁻¹ = (turn a x)⁻¹ := by
  unfold turn; group

theorem turn_turn (a b x : F) : turn a (turn b x) = turn (a*b) x := by
  unfold turn; group

theorem detect (c : Class f) (gen : Generates s) (h : ¬ Central f x) (g : F) :
    ∃ i, ¬ Link f (x*turn g (s i)) (turn g (s i)*x) := by
  by_contra! all
  have a : ∀ y ∈ Subgroup.closure (Set.range s), Link f (x*turn g y) (turn g y*x) := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact all i
    | one => simp [turn,refl]
    | mul u v _ _ p q =>
      rw [turn_product]
      exact commute_mul c p q
    | inv u _ p =>
      rw [turn_inverse]
      exact commute_inv c p
  apply h
  intro y
  have e : turn g⁻¹ y ∈ Subgroup.closure (Set.range s) := by
    rw [show Subgroup.closure (Set.range s) = ⊤ from gen]; trivial
  have d := a _ e
  rw [show turn g (turn g⁻¹ y) = y by unfold turn; group] at d
  exact d

theorem comm (e : Link f (x*y) (y*x)) : Link f ⁅x,y⁆ 1 := by
  have h := e.right (x⁻¹*y⁻¹)
  rw [show y*x*(x⁻¹*y⁻¹) = 1 by group,← mul_assoc] at h
  exact h

theorem comm_rev (e : Link f ⁅x,y⁆ 1) : Link f (x*y) (y*x) := by
  have a := e.right (y*x)
  rw [commutatorElement_def,show x*y*x⁻¹*y⁻¹*(y*x)=x*y by group,one_mul] at a
  exact a
end Growth.GapRelation
end
@[expose] public noncomputable section
namespace Growth.GapRelation
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
def kernel (f : F → ℝ) : Subgroup F where
  carrier := {x | Link f x 1}
  one_mem' := refl 1
  mul_mem' := by
    intro a b ha hb
    change Link f a 1 at ha
    have h := ha.right b
    rw [one_mul] at h
    exact h.trans hb
  inv_mem' := by
    intro a ha
    change Link f a 1 at ha
    have h := ha.right a⁻¹
    rw [mul_inv_cancel,one_mul] at h
    exact h.symm

theorem derived (h : ∀ x, Central f x) :
    commutator F ≤ kernel f := by
  rw [commutator_def,Subgroup.commutator_le]
  exact fun x _ y _ => comm (h x y)

theorem fixed (h : ∀ x, Central f x) (a : F) (ha : a ∈ commutator F) :
    f a = f 1 := by
  have e : Link f a 1 := derived h ha
  simpa using e 1
end Growth.GapRelation
end
@[expose] public noncomputable section
namespace Growth.ConjugateWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
def letter (s : I → F) (b : Bool) (i : I) := if b then s i else (s i)⁻¹

def total (s : I → F) (p : F → ℝ) :=
  ∑ b : Bool, ∑ i, ∑ g, p (turn g (letter s b i))

def count (_s : I → F) := 2*(Fintype.card I:ℝ)*Fintype.card F

def act (s : I → F) (f : F → ℝ) (a : F) := total s fun y => f (y*a)
def Eigen (s : I → F) (f : F → ℝ) (c : ℝ) := ∀ a, act s f a = c*f a

omit [Fintype I] in
theorem releft (p : F → ℝ) (x : F) : ∑ a, p (x*a) = ∑ a, p a :=
  Function.Bijective.sum_comp (Group.mulLeft_bijective x) p

omit [Fintype I] in
theorem reright (p : F → ℝ) (x : F) : ∑ a, p (a*x) = ∑ a, p a :=
  Function.Bijective.sum_comp (Group.mulRight_bijective x) p

theorem card (s : I → F) (a : ℝ) : (total s fun _ => a) = count s * a := by
  simp [total,count,mul_assoc]

theorem sum (s : I → F) (p : F → F → ℝ) :
    (total s fun y => ∑ a, p y a) = ∑ a, total s fun y => p y a := by
  unfold total
  rw [show (∑ a, ∑ b : Bool, ∑ i, ∑ g, p (turn g (letter s b i)) a) =
    ∑ b : Bool, ∑ a, ∑ i, ∑ g, p (turn g (letter s b i)) a from sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun a i =>
    ∑ g, p (turn g (letter s b i)) a)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem congr (s : I → F) {p q : F → ℝ} (e : ∀ x, p x = q x) :
    total s p = total s q := congrArg (total s) (funext e)

theorem monotone (s : I → F) {p q : F → ℝ} (e : ∀ x, p x ≤ q x) :
    total s p ≤ total s q :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => e _

theorem shift (s : I → F) (p : F → ℝ) (x : F) :
    (total s fun y => p (turn x y)) = total s p := by
  unfold total
  simp_rw [turn_turn]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    releft (fun a => p (turn a _)) x
end Growth.ConjugateWalk
end
@[expose] public noncomputable section
namespace Growth.ConjugateWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
theorem pre (s : I → F) (f : F → ℝ) (x a : F) :
    (total s fun y => f (x*(y*a))) = act s f (x*a) := by
  rw [act,← shift s (fun y => f (y*(x*a))) x]
  exact ConjugateWalk.congr s fun y => by
    dsimp [turn]
    rw [mul_assoc,inv_mul_cancel_left,mul_assoc]

theorem post (s : I → F) (f : F → ℝ) (a : F) :
    (total s fun y => f (a*y)) = act s f a := by
  simpa only [mul_one] using pre s f a 1

def diff (f : F → ℝ) (x a : F) := f (x*a)-f a

theorem Eigen.diff (e : Eigen s f c) (x : F) : Eigen s (ConjugateWalk.diff f x) c := by
  intro a
  change (total s fun y => f (x*(y*a))-f (y*a)) = c*(f (x*a)-f a)
  have r : (total s fun y => f (x*(y*a))-f (y*a)) =
      (total s fun y => f (x*(y*a)))-(total s fun y => f (y*a)) := by
    simp only [total,sum_sub_distrib]
  rw [r,pre s f x a,e (x*a),mul_sub]
  exact congrArg (fun z => c*f (x*a)-z) (e a)

omit [Fintype I] in
theorem nonzero (k : ¬ Link f x 1) : 0 < ∑ a, (diff f x a)^2 := by
  unfold Link at k
  push Not at k
  obtain ⟨a,d⟩ := k
  rw [one_mul] at d
  have h : 0 < (diff f x a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr d)
  exact h.trans_le (single_le_sum (f := fun a => (diff f x a)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a))
end Growth.ConjugateWalk
end
@[expose] public noncomputable section
namespace Growth.ConjugateWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
def en (f : F → ℝ) := ∑ a, (f a)^2
def left (f : F → ℝ) (x : F) := en (diff f x)
def right (f : F → ℝ) (x : F) := ∑ a, (f (a*x)-f a)^2

omit [Fintype I] in
theorem left_pos (cl : Class f) (h : ¬ Central f x) : 0 < left f x :=
  nonzero fun e => h (e.central cl)

omit [Fintype I] in
theorem left_nn (f : F → ℝ) (x : F) : 0 ≤ left f x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] [Group F] in
theorem identity (f g : F → ℝ) (e : en g = en f) :
    (∑ a, (g a-f a)^2) = 2*en f - 2*∑ a, g a*f a := by
  calc
    _ = ∑ a, ((g a)^2+(f a)^2-2*(g a*f a)) := sum_congr rfl fun _ _ => by ring
    _ = en g+en f-2*∑ a, g a*f a := by rw [sum_sub_distrib,sum_add_distrib,← mul_sum]; rfl
    _ = _ := by rw [e]; ring

omit [Fintype I] in
theorem left_eq (f : F → ℝ) (x : F) :
    left f x = 2*en f-2*∑ a, f (x*a)*f a :=
  identity f (fun a => f (x*a)) (releft (fun a => (f a)^2) x)

omit [Fintype I] in
theorem right_eq (f : F → ℝ) (x : F) :
    right f x = 2*en f-2*∑ a, f (a*x)*f a :=
  identity f (fun a => f (a*x)) (reright (fun a => (f a)^2) x)
end Growth.ConjugateWalk
end
@[expose] public noncomputable section
namespace Growth.WalkVariance
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
theorem mul (s : I → F) (p : F → ℝ) (b : ℝ) :
    (total s fun x => p x * b) = total s p * b := by simp only [total,sum_mul]

theorem combine (s : I → F) (p q : F → ℝ) :
    (total s fun x => 2*p x+2*q x) = 2*total s p+2*total s q := by
  simp only [total,sum_add_distrib,mul_sum]

theorem evaluate (s : I → F) (p : F → F → ℝ)
    (h : ∀ a, (total s fun y => p y a) = c*f a) :
    (total s fun y => 2*en f-2*∑ a, p y a*f a) = 2*(count s-c)*en f := by
  have v : (total s fun y => ∑ a, p y a*f a) = c*en f := by
    rw [ConjugateWalk.sum s (fun y a => p y a*f a),en,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul s (fun y => p y a),h a,sq,mul_assoc]
  have e : (total s fun y => 2*en f-2*∑ a, p y a*f a) =
      (total s fun _ => 2*en f) - 2*(total s fun y => ∑ a, p y a*f a) := by
    simp only [total,sum_sub_distrib,mul_sum]
  rw [e,ConjugateWalk.card,v]
  ring

theorem left_average (h : Eigen s f c) :
    total s (left f) = 2*(count s-c)*en f := by
  have e : left f = fun x => 2*en f-2*∑ a, f (x*a)*f a := funext (left_eq f)
  rw [e]
  exact evaluate s (fun y a => f (y*a)) (fun a => h a)

theorem right_average (h : Eigen s f c) :
    total s (right f) = 2*(count s-c)*en f := by
  have e : right f = fun x => 2*en f-2*∑ a, f (a*x)*f a := funext (right_eq f)
  rw [e]
  exact evaluate s (fun y a => f (a*y)) (fun a => (post s f a).trans (h a))
end Growth.WalkVariance
end
@[expose] public noncomputable section
namespace Growth.WalkVariance
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
omit [Fintype I] in
theorem comm_eq (f : F → ℝ) (x y : F) :
    left f ⁅x,y⁆ = ∑ a, (f (x*(y*a))-f (y*(x*a)))^2 := by
  rw [left,en,← releft (fun a => (diff f ⁅x,y⁆ a)^2) (y*x)]
  apply sum_congr rfl
  intro a _
  rw [diff,commutatorElement_def,
    show x*y*x⁻¹*y⁻¹*(y*x*a)=x*(y*a) by group,mul_assoc y]

omit [Fintype I] in
theorem two (cl : Class f) (x y : F) :
    left f ⁅x,y⁆ ≤ 2*left (diff f x) y + 2*right (diff f x) y := by
  rw [comm_eq,left,en,right,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have e : f (x*(y*a))-f (y*(x*a)) =
      diff (diff f x) y a - (diff f x (a*y)-diff f x a) := by
    unfold diff
    rw [cl y (x*a),cl y a,mul_assoc x a y]
    ring
  rw [e]
  nlinarith only [sq_nonneg
    (diff (diff f x) y a + (diff f x (a*y)-diff f x a))]

theorem upper (cl : Class f) (h : Eigen s f c) (x : F) :
    (total s fun y => left f ⁅x,y⁆) ≤ 8*(count s-c)*left f x := by
  refine (monotone s (two cl x)).trans ?_
  rw [combine s (left (diff f x)) (right (diff f x)),
    left_average (h.diff x),right_average (h.diff x),left]
  exact le_of_eq (by ring)
end Growth.WalkVariance
end
@[expose] public noncomputable section
namespace Growth.WalkVariance
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
omit [Fintype I] in
theorem central_sum (f : F → ℝ) (x y : F) (cen : Central f ⁅x,y⁆) (a : F) :
    ∑ g, diff f ⁅x,y⁆ (turn g y*a) = 0 := by
  have e (g : F) : f (⁅x,y⁆*(turn g y*a)) = f (turn (g*x) y*a) := by
    calc
      _ = f (⁅x,y⁆*g*(y*g⁻¹*a)) := by congr 1; unfold turn; group
      _ = f (g*⁅x,y⁆*(y*g⁻¹*a)) := cen _ _
      _ = _ := by congr 1; rw [commutatorElement_def]; unfold turn; group
  simp_rw [diff,e]
  rw [sum_sub_distrib,reright (fun g => f (turn g y*a)) x,sub_self]

omit [Fintype I] in
theorem central_cost (f : F → ℝ) (x y g : F)
    (cen : Central f ⁅x,turn g y⁆) :
    ∑ a, left (diff f ⁅x,turn g y⁆) (turn a y) =
      2*Fintype.card F*left f ⁅x,turn g y⁆ := by
  let z := ⁅x,turn g y⁆
  have a (u : F) : ∑ b, diff f z (turn b y*u) = 0 := by
    have w := central_sum f x _ cen u
    simp_rw [turn_turn] at w
    rw [reright (fun b => diff f z (turn b y*u)) g] at w
    exact w
  have j : (∑ b, ∑ u, diff f z (turn b y*u)*diff f z u) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun u _ => by rw [← sum_mul,a u,zero_mul]
  change ∑ b, left (diff f z) (turn b y) = 2*Fintype.card F*left f z
  simp_rw [left_eq (diff f z)]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,j,left,en]
  ring
end Growth.WalkVariance
end
@[expose] public noncomputable section
namespace Growth.ClassGap
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open WalkVariance
def Near (s : I → F) (c : ℝ) := 4*(count s-c) < (Fintype.card F:ℝ)

theorem index_cost (s : I → F) (p : F → ℝ) (nn : ∀ x, 0 ≤ p x)
    (b : Bool) (i : I) :
    (∑ g, p (turn g (letter s b i))) ≤ total s p := by
  refine le_trans ?_ (single_le_sum (f := fun d => ∑ j, ∑ g, p (turn g (letter s d j)))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _) (mem_univ b))
  exact single_le_sum (f := fun j => ∑ g, p (turn g (letter s b j)))
    (fun _ _ => sum_nonneg fun _ _ => nn _) (mem_univ i)

theorem central_trivial (e : Eigen s f c) (p : Near s c)
    (b : Bool) (i : I) (x g : F) (h : Central f ⁅x,turn g (letter s b i)⁆) :
    Link f (x*turn g (letter s b i)) (turn g (letter s b i)*x) := by
  apply comm_rev
  by_contra n
  let z := ⁅x,turn g (letter s b i)⁆
  have pos : 0 < left f z := nonzero n
  have a := index_cost s (left (diff f z)) (left_nn _) b i
  rw [left_average (e.diff z)] at a
  have q := (central_cost f x _ g h).symm.le.trans a
  change 2*Fintype.card F*left f z ≤ 2*(count s-c)*left f z at q
  have v := le_of_mul_le_mul_right q pos
  unfold Near at p
  linarith only [v,p,Nat.cast_nonneg (α := ℝ) (Fintype.card F)]

theorem active (cl : Class f) (gen : Generates s)
    (e : Eigen s f c) (p : Near s c) (h : ¬ Central f x) (b : Bool) (g : F) :
    ∃ i, ¬ Central f ⁅x,turn g (letter s b i)⁆ := by
  obtain ⟨i,ne⟩ := detect cl gen h g
  refine ⟨i,fun cen => ne ?_⟩
  have l := central_trivial e p b i x g cen
  cases b
  · simp only [letter,Bool.false_eq_true,ite_false,turn_inverse] at l
    simpa only [inv_inv] using commute_inv cl l
  · exact l
end Growth.ClassGap
end
@[expose] public noncomputable section
namespace Growth.ClassGap
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open WalkVariance
theorem lower (cl : Class f) (gen : Generates s) (e : Eigen s f c)
    (p : Near s c) (h : ¬ Central f x)
    (least : ∀ z, ¬ Central f z → left f x ≤ left f z) :
    2*Fintype.card F*left f x ≤ total s fun y => left f ⁅x,y⁆ := by
  have l (b : Bool) :
      (Fintype.card F:ℝ)*left f x ≤ ∑ i, ∑ g, left f ⁅x,turn g (letter s b i)⁆ := by
    rw [sum_comm]
    have w (g : F) (_ : g ∈ univ) :
        left f x ≤ ∑ i, left f ⁅x,turn g (letter s b i)⁆ := by
      obtain ⟨i,v⟩ := active cl gen e p h b g
      exact (least _ v).trans (single_le_sum
        (f := fun j => left f ⁅x,turn g (letter s b j)⁆)
        (fun _ _ => left_nn ..) (mem_univ i))
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum w
  have a := sum_le_sum (s := (univ : Finset Bool)) fun b _ => l b
  simpa only [total,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat,mul_assoc] using a

theorem abelian (cl : Class f) (gen : Generates s) (e : Eigen s f c)
    (p : Near s c) : ∀ x, Central f x := by
  by_contra! h
  let bad := univ.filter (fun y => ¬ Central f y)
  obtain ⟨y,v⟩ := h
  have ne : bad.Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  obtain ⟨x,hx,m⟩ := bad.exists_min_image (left f) ne
  have nn : ¬ Central f x := (mem_filter.mp hx).2
  have l := lower cl gen e p nn (fun z d => m z (mem_filter.mpr ⟨mem_univ _,d⟩))
  have c₀ := le_of_mul_le_mul_right (l.trans (upper cl e x)) (left_pos cl nn)
  unfold Near at p
  linarith only [p,c₀]

theorem constant (cl : Class f) (gen : Generates s) (e : Eigen s f c)
    (p : Near s c) (x : F) (mem : x ∈ commutator F) : f x = f 1 :=
  fixed (abelian cl gen e p) x mem
end Growth.ClassGap
end
@[expose] public noncomputable section
namespace Growth.ClassGap
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open WalkVariance
def average (f : F → ℝ) (b a : F) := ∑ g, f (b*turn g a)

omit [Fintype I] in
theorem symmetric (f : F → ℝ) (b : F) : Class (average f b) := by
  intro x y
  have e (g : F) : turn g (x*y) = turn (g*x) (y*x) := by unfold turn; group
  unfold average
  simp_rw [e]
  exact reright (fun g => f (b*turn g (y*x))) x

theorem shifted (e : Eigen s f c) (b : F) : Eigen s (average f b) c := by
  intro a
  have j (g : F) :
      (total s fun y => f (b*turn g (y*a))) = c * f (b*turn g a) := by
    rw [← e (b*turn g a),act,← shift s (fun y => f (y*(b*turn g a))) (b*g)]
    exact ConjugateWalk.congr s fun y => by congr 1; unfold turn; group
  unfold act average
  rw [ConjugateWalk.sum s (fun y g => f (b*turn g (y*a))),mul_sum]
  exact sum_congr rfl fun g _ => j g

theorem coset (gen : Generates s) (e : Eigen s f c) (p : Near s c) (b : F)
    (x : F) (hx : x ∈ commutator F) :
    ∑ g, f (b*turn g x) = (Fintype.card F:ℝ) * f b := by
  have a := constant (symmetric f b) gen (shifted e b) p x hx
  simpa [average,turn] using a
end Growth.ClassGap
end
@[expose] public noncomputable section
namespace Growth.ClassGap
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open WalkVariance
theorem zero (gen : Generates s) (e : Eigen s f c) (p : Near s c)
    (x : F) (hx : x ∈ commutator F) : ∑ g, right f (turn g x) = 0 := by
  have a : (∑ g, ∑ b, f (b*turn g x)*f b) = (Fintype.card F:ℝ)*en f := by
    rw [sum_comm,en,mul_sum]
    exact sum_congr rfl fun b _ => by rw [← sum_mul,coset gen e p b x hx,sq,mul_assoc]
  simp_rw [right_eq]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,a]
  ring

theorem scalar_gap (gen : Generates s) (e : Eigen s f c) (p : Near s c)
    (x : F) (hx : x ∈ commutator F) (b : F) : f (b*x) = f b := by
  have a : (f (b*x)-f b)^2 ≤ right f x := single_le_sum
    (f := fun a => (f (a*x)-f a)^2) (fun _ _ => sq_nonneg _) (mem_univ b)
  have u := single_le_sum (f := fun g => right f (turn g x))
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 1)
  rw [zero gen e p x hx,show turn 1 x = x by simp [turn]] at u
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (a.trans u) (sq_nonneg _)))
end Growth.ClassGap
end
@[expose] public noncomputable section
namespace Growth.LazyWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
abbrev Space (F : Type*) [Fintype F] := EuclideanSpace ℝ F

def lazy (s : I → F) : Space F →ₗ[ℝ] Space F where
  toFun v := WithLp.toLp 2 fun a => (act s v a/count s + v a)/2
  map_add' u v := by
    ext a
    change (act s (fun x => u x+v x) a/count s + (u a+v a))/2 = _
    simp only [act,total,sum_add_distrib,PiLp.add_apply]
    ring
  map_smul' r v := by
    ext a
    change (act s (fun x => r*v x) a/count s + r*v a)/2 = _
    simp only [act,total,← mul_sum,RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
    ring

theorem apply (s : I → F) (u : Space F) (a : F) :
    lazy s u a = (act s u a/count s + u a)/2 := rfl

omit [Group F] in
theorem dot (u v : Space F) : ⟪u,v⟫ = ∑ a, u a*v a := by
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]

theorem invert (s : I → F) (p : F → ℝ) :
    (total s fun y => p y⁻¹) = total s p := by
  unfold total
  simp only [Fintype.sum_bool,letter,ite_true,Bool.false_eq_true,ite_false,
    turn_inverse,inv_inv]
  exact add_comm _ _

theorem swap (v w : F → ℝ) (y : F) :
    ∑ a, v (y*a)*w a = ∑ a, w (y⁻¹*a)*v a := by
  rw [← releft (fun a => w (y⁻¹*a)*v a) y]
  simp only [inv_mul_cancel_left,mul_comm]

theorem balance (s : I → F) (v w : F → ℝ) :
    ∑ a, act s v a * w a = ∑ a, act s w a * v a := by
  have e (v w : F → ℝ) : (∑ a, act s v a*w a) =
      total s (fun y => ∑ a, v (y*a)*w a) := by
    rw [ConjugateWalk.sum s (fun y a => v (y*a)*w a)]
    exact sum_congr rfl fun a _ => (WalkVariance.mul s _ _).symm
  rw [e,e,← invert s (fun y => ∑ a, w (y*a)*v a)]
  exact ConjugateWalk.congr s (swap v w)
end Growth.LazyWalk
end
@[expose] public noncomputable section
namespace Growth.LazyWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
theorem symmetric (s : I → F) : (lazy s).IsSymmetric := by
  have r (v w : Space F) : ⟪lazy s v,w⟫ =
      ((∑ a, act s v a * w a) / count s + ⟪v,w⟫) / 2 := by
    rw [dot,dot,sum_div]
    rw [← sum_add_distrib,Finset.sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [apply]
    ring
  intro v w
  rw [r,real_inner_comm (lazy s w) v,r,balance,real_inner_comm w v]

theorem bounded (s : I → F) (f : F → ℝ) (a b : F) (m : ∀ y, |f y| ≤ |f b|) :
    |act s f a| ≤ count s * |f b| := by
  rw [act]
  have e := ConjugateWalk.monotone s (p := fun x => f (x*a)) (q := fun _ => |f b|)
    (fun x => (le_abs_self _).trans (m _))
  have d := ConjugateWalk.monotone s (q := fun x => f (x*a)) (p := fun _ => -|f b|)
    (fun x => (abs_le.mp (m _)).1)
  rw [ConjugateWalk.card] at e d
  rw [mul_neg] at d
  exact abs_le.mpr ⟨d,e⟩

variable [Nonempty I]

theorem count_pos (s : I → F) : 0 < count s := by unfold count; positivity

theorem eigen (e : lazy s v₀ = lam • v₀) :
    Eigen s v₀ ((2*lam-1)*count s) := by
  intro a
  have q := congrArg (fun z : Space F => z a) e
  change lazy s v₀ a = lam*v₀ a at q
  rw [apply] at q
  have r : act s v₀ a/count s = (2*lam-1)*v₀ a := by linarith
  rw [div_eq_iff (count_pos _).ne'] at r
  rw [r,mul_right_comm]
end Growth.LazyWalk
end
@[expose] public noncomputable section
namespace Growth.LazyWalk
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
variable [Nonempty I]

theorem positive (e : lazy s v₀ = lam • v₀) (ne : v₀ ≠ 0) : 0 ≤ lam := by
  obtain ⟨a,_,m⟩ := univ.exists_max_image (fun x => |v₀ x|) univ_nonempty
  have p : 0 < |v₀ a| := by
    by_contra! d
    exact ne (by ext b; exact abs_nonpos_iff.mp ((m b (mem_univ _)).trans d))
  have h := bounded s v₀ a a (fun b => m b (mem_univ _))
  rw [eigen e a,abs_mul,abs_mul,abs_of_pos (count_pos _)] at h
  have t := le_of_mul_le_mul_right h p
  have u := le_of_mul_le_mul_right (t.trans_eq (one_mul _).symm) (count_pos s)
  linarith only [(abs_le.mp u).1]

def drop (I : Type*) [Fintype I] := 1/(16*(Fintype.card I:ℝ))

theorem large (gen : Generates s) (e : lazy s v₀ = lam • v₀)
    (p : 1-drop I < lam) (x : F) (hx : x ∈ commutator F) :
    v₀ x = v₀ 1 := by
  have d : 1-lam < 1/(16*(Fintype.card I:ℝ)) := by unfold drop at p; linarith
  rw [lt_div_iff₀ (by positivity)] at d
  have a : Near s ((2*lam-1)*count s) := by
    unfold Near count
    linarith only [mul_lt_mul_of_pos_right d (by positivity : (0:ℝ) < Fintype.card F)]
  simpa using scalar_gap gen (eigen e) a x hx 1

def unit (F : Type*) [Fintype F] : Space F := WithLp.toLp 2 fun _ => 1

theorem fixed (s : I → F) : lazy s (unit F) = unit F := by
  ext x
  rw [apply]
  change ((total s (fun _ => (1:ℝ)))/count s + 1)/2 = 1
  rw [ConjugateWalk.card,mul_one,div_self (count_pos _).ne']
  norm_num

theorem constant (e : lazy s v₀ = lam • v₀) (p : lam ≠ 1) :
    ⟪v₀,unit F⟫ = 0 := by
  have r := symmetric s v₀ (unit F)
  rw [fixed,e,real_inner_smul_left] at r
  exact (mul_eq_zero.mp (show (lam-1)*⟪v₀,unit F⟫=0 by linarith only [r])).resolve_left
    (sub_ne_zero.mpr p)
end Growth.LazyWalk
end
@[expose] public noncomputable section
namespace Growth.ReturnWeight
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
open LazyWalk
variable {n β θ d u₀ u₁ : ℝ}
theorem scalar (np : 1 ≤ n) (p : 0 ≤ β) (d₁ : β ≠ 1 → d = 0)
    (d₂ : u₀ ≠ u₁ → 2*n*β^m ≤ 1) :
    8*n*u₀*d - 4*d^2 - n*(u₀^2+u₁^2) ≤ 4*n^2*(β^m*u₀*u₁) := by
  have n0 : 0 < n := by linarith
  have a : 0 ≤ n*(u₀^2+u₁^2) := by positivity
  by_cases b : u₀ = u₁
  · rw [← b]
    rw [← b] at a
    by_cases e : β = 1
    · rw [e,one_pow]
      linarith only [a,sq_nonneg (n*u₀-d)]
    · rw [d₁ e]
      linarith only [a,show 0 ≤ n^2*β^m*u₀^2 by positivity]
  have q := d₂ b
  have v : β ≠ 1 := by
    intro e
    rw [e,one_pow] at q
    linarith
  rw [d₁ v]
  have e := mul_le_mul_of_nonneg_right q a
  have z := mul_nonneg (show 0 ≤ n^2*β^m by positivity) (sq_nonneg (u₀+u₁))
  linarith only [e,z]

theorem time [Nonempty I] (F : Type*) [Fintype F] [Nonempty F]
    (length : 16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ m)
    (p : 0 ≤ β) (h : β ≤ 1 - drop I) :
    2*(Fintype.card F:ℝ)*β^m ≤ 1 := by
  have a : β ≤ exp (-drop I) := by linarith [add_one_le_exp (-drop I)]
  have t : log (2*(Fintype.card F:ℝ)) ≤ m*drop I := by
    rw [drop,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact (mul_comm ..).le.trans length
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p a m) (by positivity)).trans
  rw [← exp_nat_mul,mul_neg,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact (log_le_iff_le_exp (by positivity)).mp t
end Growth.ReturnWeight
end
@[expose] public noncomputable section
namespace Growth.ReturnWeight
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
open LazyWalk
variable {n β θ d u₀ u₁ : ℝ}
omit [Fintype I] [Group F] in
theorem single (a : F) (v : Space F) :
    ⟪EuclideanSpace.single a 1,v⟫ = v a := by
  simp [EuclideanSpace.inner_single_left]

omit [Fintype I] [Group F] in
theorem single' (a : F) (v : Space F) :
    ⟪v,EuclideanSpace.single a 1⟫ = v a := by rw [real_inner_comm,single]

variable {d₀ : Type*} [Fintype d₀] (b : OrthonormalBasis d₀ ℝ (Space F))

omit [Fintype I] [Group F] in
theorem coordinates (a : F) (v : Space F) :
    (∑ j, b j a * ⟪b j,v⟫) = v a := by
  have z := b.sum_inner_mul_inner (EuclideanSpace.single a 1) v
  simpa only [single] using z

omit [Fintype I] [Group F] in
theorem line (a : F) : (∑ j, b j a*⟪b j,unit F⟫) = 1 := coordinates b a _

omit [Fintype I] [Group F] in
theorem mass (a : F) : ∑ j, (b j a)^2 = 1 := by
  simpa [sq,single',EuclideanSpace.single,PiLp.single_apply] using
    coordinates b a (EuclideanSpace.single a 1)

omit [Fintype I] [Group F] in
theorem norm_const : ∑ j, (⟪b j,unit F⟫)^2 = (Fintype.card F:ℝ) := by
  have h := b.sum_inner_mul_inner (unit F) (unit F)
  have w : ⟪unit F,unit F⟫ = (Fintype.card F:ℝ) := by rw [dot]; simp [unit]
  rw [w] at h
  simp_rw [fun x => real_inner_comm x (unit F)] at h
  simpa only [sq] using h

theorem coordinate (e : lazy s v₀ = lam • v₀) (m : ℕ) (x : F) :
    ⟪v₀,(lazy s ^ m) (EuclideanSpace.single x 1)⟫ = lam^m*v₀ x := by
  have a : (lazy s ^ m) v₀ = lam^m • v₀ := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      change lazy s ((lazy s ^ i) v₀) = _
      rw [ih,map_smul,e,smul_smul,pow_succ]
  rw [← (LazyWalk.symmetric s).pow m _ _,a,real_inner_smul_left,single']
end Growth.ReturnWeight
end
@[expose] public noncomputable section
namespace Growth.ReturnWeight
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
open LazyWalk
variable {n β θ d u₀ u₁ : ℝ}
variable [Nonempty I]

theorem contribution (gen : Generates s)
    (length : 16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ m)
    (x : F) (hx : x ∈ commutator F) (e : lazy s v₀ = lam • v₀) (ne : v₀ ≠ 0) :
    8*(Fintype.card F:ℝ)*v₀ 1*⟪v₀,unit F⟫ - 4*⟪v₀,unit F⟫^2 -
      (Fintype.card F:ℝ)*((v₀ 1)^2+(v₀ x)^2) ≤
        4*(Fintype.card F:ℝ)^2*(v₀ x*⟪v₀,(lazy s^m) (EuclideanSpace.single 1 1)⟫) := by
  rw [coordinate e m, mul_comm (v₀ x)]
  apply scalar (by exact_mod_cast (Fintype.card_pos (α := F))) (positive e ne)
    (LazyWalk.constant e)
  exact fun h => time F length (positive e ne)
    (le_of_not_gt (fun g => h (large gen e g x hx).symm))

theorem reaches (gen : Generates s)
    (length : 16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ m)
    (x : F) (hx : x ∈ commutator F) :
    0 < (lazy s^m) (EuclideanSpace.single 1 1) x := by
  let a := LazyWalk.symmetric s
  let b := a.eigenvectorBasis rfl
  have r (i) (_ : i ∈ univ) :=
    contribution gen length x hx (a.apply_eigenvectorBasis rfl i) (b.orthonormal.ne_zero i)
  have p := sum_le_sum r
  simp only [sum_sub_distrib,mul_assoc (8*(Fintype.card F:ℝ)),← mul_sum,sum_add_distrib,
    line (a.eigenvectorBasis rfl),coordinates (a.eigenvectorBasis rfl),
    mass (a.eigenvectorBasis rfl),norm_const (a.eigenvectorBasis rfl)] at p
  have g : 0 < (Fintype.card F:ℝ) := by positivity
  have l : 0 < 4*(Fintype.card F:ℝ)^2 *
      ((lazy s^m) (EuclideanSpace.single 1 1) x) := by linarith only [p,g]
  exact pos_of_mul_pos_right l (by positivity)
end Growth.ReturnWeight
end
@[expose] public noncomputable section
namespace Growth.ConjugateLength
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
open LazyWalk
variable {n β θ d u₀ u₁ : ℝ}
open scoped Pointwise
def letters (s : I → F) : Set F := {x | x = 1 ∨ ∃ b i g, x = turn g (letter s b i)}

omit [Fintype I] [Fintype F] in
theorem inv (s : I → F) (g : F) (b : Bool) (i : I) :
    (turn g (letter s b i))⁻¹ ∈ letters s := by
  refine Or.inr ⟨!b,i,g,?_⟩
  rw [← turn_inverse]
  cases b <;> simp [letter]

theorem support (s : I → F) (m : ℕ) (x : F) (far : x ∉ letters s ^ m) :
    (lazy s^m) (EuclideanSpace.single 1 1) x = 0 := by
  induction m generalizing x with
  | zero =>
    have ne : x ≠ 1 := by simpa using far
    simp [EuclideanSpace.single,ne]
  | succ m ih =>
    rw [pow_succ'] at far
    have n : x ∉ letters s ^ m := fun k => far
      (by simpa using Set.mul_mem_mul (show (1:F) ∈ letters s from Or.inl rfl) k)
    have z (g : F) (b : Bool) (i : I) :
        turn g (letter s b i)*x ∉ letters s ^ m := by
      intro t
      exact far (by simpa using Set.mul_mem_mul (inv s g b i) t)
    rw [pow_succ']
    change lazy s ((lazy s^m) (EuclideanSpace.single 1 1)) x = _
    rw [LazyWalk.apply,ih x n]
    have a : act s ((lazy s^m) (EuclideanSpace.single 1 1)) x = 0 := by
      unfold act total
      refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => sum_eq_zero fun g _ => ?_
      exact ih (turn g (letter s b i)*x) (z g b i)
    rw [a,zero_div,zero_add,zero_div]
end Growth.ConjugateLength
end
@[expose] public noncomputable section
namespace Growth.ConjugateLength
open Finset
open scoped Classical commutatorElement
set_option maxHeartbeats 620000
variable {F I : Type*} [Group F] {f : F → ℝ} {x y z u v : F} {s : I → F}
open GapRelation
variable [Fintype I] [Fintype F] {c : ℝ}
open ConjugateWalk
open ClassGap Module Real
open scoped RealInnerProductSpace
variable {v₀ : EuclideanSpace ℝ F} {lam : ℝ} {m : ℕ}
open LazyWalk
variable {n β θ d u₀ u₁ : ℝ}
open scoped Pointwise
variable [Nonempty I]

theorem short (gen : Generates s)
    (length : 16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ m)
    (x : F) (hx : x ∈ commutator F) : x ∈ letters s ^ m := by
  by_contra far
  exact (ReturnWeight.reaches gen length x hx).ne' (support s m x far)

theorem derived_length (s : I → F) (gen : Subgroup.closure (Set.range s) = ⊤) :
    (commutator F : Set F) ⊆
      letters s ^ ⌈16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ))⌉₊ :=
  fun x hx => short (s := s) gen (Nat.le_ceil _) x hx
end Growth.ConjugateLength
end

/- Growth project. Lifting an inner action and restricting to short elements.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.KernelCover
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
structure Metric (L : J → ℕ) : Prop where
  one : L 1 = 0
  mul : ∀ x y, L (x*y) ≤ L x+L y
  inv : ∀ x, L x⁻¹ = L x

structure Lifts (L : J → ℕ) (q : J →* F) (m : ℕ) : Prop where
  central : q.ker ≤ center J
  lift : ∀ u ∈ commutator F, ∃ y : J, L y ≤ m ∧ q y = u

def centralPart (B : Finset J) (q : J →* F) := B.filter (fun x => q x = 1)

def layer (B : Finset J) (q : J →* F) (L : J → ℕ) (m : ℕ) :=
  centralPart B q ∪ B.filter (fun x => L x ≤ m ∧ q x ∈ commutator F)

theorem subset (B : Finset J) (q : J →* F) (L : J → ℕ) (m : ℕ) :
    layer B q L m ⊆ B := union_subset (filter_subset ..) (filter_subset ..)

theorem central (B : Finset J) (l : Lifts L q m) :
    gen (centralPart B q) ≤ center J := by
  exact gen_le.mpr fun y hy => l.central (show y ∈ q.ker from (mem_filter.mp hy).2)

theorem normal (B : Finset J) (l : Lifts L q m) :
    (gen (centralPart B q)).Normal := by
  constructor
  intro n hn g
  rw [mem_center_iff.mp (central B l hn) g,mul_inv_cancel_right]
  exact hn

theorem central_chain (e : (1:J) ∈ B) (l : Lifts L q m) :
    ShortChain B (gen (centralPart B q)) := by
  have empty : gen (∅ : Finset J) = ⊥ := by simp [gen]
  have start : ShortChain B (gen (∅ : Finset J)) := by
    rw [empty]
    exact ShortChain.start (by intro x hx; rwa [mem_bot.mp hx])
  apply start.abelian (filter_subset ..) (empty_subset _)
  · rw [empty]; exact bot_le
  · rw [empty]
    exact (commutator_mono (central B l) (le_refl _)).trans_eq
      (commutator_center_left _)
end Growth.KernelCover
end
@[expose] public noncomputable section
namespace Growth.KernelCover
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
def Rep (B : Finset J) (q : J →* F) (L : J → ℕ) (m : ℕ) (x : J) : Prop :=
  ∃ y, L y ≤ m ∧ q y ∈ commutator F ∧ y⁻¹*x ∈ gen (centralPart B q)

theorem basic (d : Metric L) (l : Lifts L q m) (room : ∀ z, L z ≤ 3*m → z ∈ B)
    (h : L x ≤ 2*m) (p : q x ∈ commutator F) : Rep B q L m x := by
  obtain ⟨y,e,v⟩ := l.lift _ p
  have k : L (y⁻¹*x) ≤ 3*m := by linarith only [d.mul y⁻¹ x,d.inv y,e,h]
  exact ⟨y,e,v.symm ▸ p,BGT.Gap.letter (show y⁻¹*x ∈ centralPart B q from
    mem_filter.mpr ⟨room _ k,by rw [map_mul,map_inv,v,inv_mul_cancel]⟩)⟩

theorem Rep.inv (d : Metric L) (l : Lifts L q m)
    (u : Rep B q L m x) : Rep B q L m x⁻¹ := by
  obtain ⟨y,a,b,c⟩ := u
  have v := (normal B l).conj_mem _ ((gen (centralPart B q)).inv_mem c) y
  refine ⟨y⁻¹,by rwa [d.inv],by rw [map_inv];exact (commutator F).inv_mem b,?_⟩
  rw [show y*(y⁻¹*x)⁻¹*y⁻¹ = (y⁻¹)⁻¹*x⁻¹ by group] at v
  exact v

theorem Rep.mul (d : Metric L) (l : Lifts L q m)
    (room : ∀ z, L z ≤ 3*m → z ∈ B) (u : Rep B q L m x) (v : Rep B q L m y) :
    Rep B q L m (x*y) := by
  let H := gen (centralPart B q)
  obtain ⟨a,h,e,c⟩ := u
  obtain ⟨b,k,f,g⟩ := v
  obtain ⟨z,r,p,q₁⟩ := basic d l room
    (show L (a*b) ≤ 2*m by linarith only [h,k,d.mul a b])
    (by rw [map_mul]; exact (commutator F).mul_mem e f)
  have i := (normal B l).conj_mem _ c b⁻¹
  have y₀ := H.mul_mem q₁ (H.mul_mem i g)
  rw [show z⁻¹*(a*b)*(b⁻¹*(a⁻¹*x)*(b⁻¹)⁻¹*(b⁻¹*y))=z⁻¹*(x*y) by group] at y₀
  exact ⟨z,r,p,y₀⟩
end Growth.KernelCover
end
@[expose] public noncomputable section
namespace Growth.KernelCover
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
theorem cover (d : Metric L) (l : Lifts L q m) (room : ∀ z, L z ≤ 3*m → z ∈ B) :
    ShortCover B (gen (centralPart B q)) (gen (layer B q L m)) := by
  have work (x : J) (h : x ∈ gen (layer B q L m)) : Rep B q L m x := by
    unfold gen at h
    induction h using Subgroup.closure_induction with
    | mem a h =>
      rcases mem_union.mp h with c|r
      · exact ⟨1,by rw [d.one];omega,by simp,by rw [inv_one,one_mul];exact BGT.Gap.letter c⟩
      · obtain ⟨_,s,p⟩ := mem_filter.mp r
        exact ⟨a,s,p,by simp⟩
    | one => exact ⟨1,by rw [d.one];omega,by simp,by simp⟩
    | mul a b _ _ e f => exact Rep.mul d l room e f
    | inv a _ e => exact Rep.inv d l e
  intro x hx
  obtain ⟨y,p,_,r⟩ := work x hx
  exact ⟨y,room y (by omega),r⟩

theorem member (d : Metric L) (l : Lifts L q m) (room : ∀ z, L z ≤ 3*m → z ∈ B)
    (h : L x ≤ 2*m) (p : q x ∈ commutator F) : x ∈ gen (layer B q L m) := by
  obtain ⟨y,r,u,v⟩ := basic d l room h p
  have e : y ∈ gen (layer B q L m) := BGT.Gap.letter
    (mem_union.mpr (.inr (mem_filter.mpr ⟨room _ (by omega),r,u⟩)))
  have z : gen (centralPart B q) ≤ gen (layer B q L m) := gen_mono subset_union_left
  simpa using (gen (layer B q L m)).mul_mem e (z v)

theorem first (d : Metric L) (l : Lifts L q m) (room : ∀ z, L z ≤ 3*m → z ∈ B) :
    ShortChain B (gen (layer B q L m)) := by
  let := normal B l
  exact (central_chain (room 1 (by rw [d.one]; omega)) l).cover
    (gen_mono subset_union_left) (by rw [normalizer_eq_top];exact le_top) (cover d l room)
end Growth.KernelCover
end
@[expose] public noncomputable section
namespace Growth.InnerAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open KernelCover ConjugateLength Real
variable {I : Type*} {s : I → F} {p : ℕ}
structure Mark (L : J → ℕ) (X : Finset J) (R A : ℕ) : Prop where
  metric : KernelCover.Metric L
  gen : BGT.Gap.gen X = ⊤
  size : ∀ g ∈ X, L g ≤ R
  move : ∀ g h, L (g*h*g⁻¹) ≤ L h+2*A

theorem small (a : Mark L X R A) (x u : J) (z : J) (hz : z ∈ X) :
    L (u*⁅x,z⁆*u⁻¹) ≤ 2*(R+2*A) := by
  have d := a.metric
  have e := a.move u ⁅x,z⁆
  rw [commutatorElement_def] at e ⊢
  linarith only [e,d.mul (x*z*x⁻¹) z⁻¹,a.move x z,a.size z hz,d.inv z]

theorem all_commutators (a : Mark L X R A) (D : Subgroup J)
    (h : ∀ x u z : J, z ∈ X → u*⁅x,z⁆*u⁻¹ ∈ D) : commutator J ≤ D := by
  have c (x y : J) (hy : y ∈ gen X) : ∀ u, u*⁅x,y⁆*u⁻¹ ∈ D := by
    unfold gen at hy
    induction hy using Subgroup.closure_induction with
    | mem z hz => exact fun u => h x u z hz
    | one => intro u; simp
    | mul v w _ _ iv iw =>
      intro u
      rw [show u*⁅x,v*w⁆*u⁻¹ = u*⁅x,v⁆*u⁻¹ * ((u*v)*⁅x,w⁆*(u*v)⁻¹) by
        simp only [commutatorElement_def];group]
      exact D.mul_mem (iv _) (iw _)
    | inv v _ i =>
      intro u
      rw [show u*⁅x,v⁻¹⁆*u⁻¹ = ((u*v⁻¹)*⁅x,v⁆*(u*v⁻¹)⁻¹)⁻¹ by
        simp only [commutatorElement_def];group]
      exact D.inv_mem (i _)
  rw [commutator_def,commutator_le]
  intro x _ y hy
  rw [← a.gen] at hy
  simpa using c x y hy 1

theorem chain (a : Mark L X R A) (l : Lifts L q m) (big : R+2*A ≤ m)
    (room : ∀ z, L z ≤ 3*m → z ∈ B) : SeriesAt B (⊤ : Subgroup J) := by
  have u : commutator J ≤ gen (layer B q L m) := by
    apply all_commutators a
    intro x u z hz
    apply member a.metric l room ((small a x u z hz).trans (by omega))
    rw [map_mul,map_mul,map_inv,map_commutatorElement]
    exact Subgroup.Normal.conj_mem (H := commutator F) _
      (Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)) _
  apply series_of_short
  rw [← a.gen]
  apply (KernelCover.first a.metric l room).abelian
  · exact fun z p => room _ ((a.size z p).trans (by omega))
  · exact KernelCover.subset ..
  · rw [a.gen];exact le_top
  · rw [a.gen];exact u
end Growth.InnerAction
end
@[expose] public noncomputable section
namespace Growth.InnerAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open KernelCover ConjugateLength Real
variable {I : Type*} {s : I → F} {p : ℕ}
def Generators (q : J →* F) (X : Finset J) (s : I → F) :=
  ∀ i, ∃ x ∈ X, q x = s i

theorem single (a : Mark L X R A) (onto : Function.Surjective q)
    (lift : Generators q X s) {z : F} (h : z ∈ letters s) :
    ∃ x : J, L x ≤ R+2*A ∧ q x = z := by
  rcases h with rfl | ⟨b,i,g,rfl⟩
  · exact ⟨1,by rw [a.metric.one];omega,map_one q⟩
  obtain ⟨y,p,e⟩ := lift i
  obtain ⟨t,rfl⟩ := onto g
  have h : ∃ w, L w ≤ R ∧ q w = ConjugateWalk.letter s b i := by
    cases b
    · exact ⟨y⁻¹,by rw [a.metric.inv];exact a.size y p,by simp [ConjugateWalk.letter,e]⟩
    · exact ⟨y,a.size y p,e⟩
  obtain ⟨w,c,d⟩ := h
  exact ⟨t*w*t⁻¹,(a.move t w).trans (by omega),by simp [GapRelation.turn,d]⟩

theorem word (a : Mark L X R A) (onto : Function.Surjective q)
    (lift : Generators q X s) {z : F} (h : z ∈ letters s ^ p) :
    ∃ x : J, L x ≤ p*(R+2*A) ∧ q x = z := by
  induction p generalizing z with
  | zero =>
    have : z = 1 := by simpa using h
    exact ⟨1,by simp [a.metric.one],by rw [map_one,this]⟩
  | succ p ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp h
    obtain ⟨v,pv,ev⟩ := ih hx
    obtain ⟨w,pw,ew⟩ := single a onto lift hy
    refine ⟨v*w,?_,by rw [map_mul,ev,ew]⟩
    rw [Nat.succ_mul]
    exact (a.metric.mul v w).trans (Nat.add_le_add pv pw)
end Growth.InnerAction
end
@[expose] public noncomputable section
namespace Growth.InnerAction
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type*} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open KernelCover ConjugateLength Real
variable {I : Type*} {s : I → F} {p : ℕ}
variable [Fintype F] [Fintype I] [Nonempty I]

theorem inner_series (a : Mark L X R A) (onto : Function.Surjective q)
    (cen : q.ker ≤ center J) (lift : Generators q X s) (gen : GapRelation.Generates s)
    (length : 16*(Fintype.card I:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ p)
    (room : ∀ z, L z ≤ 3*((p+1)*(R+2*A)) → z ∈ B) :
    SeriesAt B (⊤ : Subgroup J) := by
  have e : Lifts L q ((p+1)*(R+2*A)) := by
    refine ⟨cen,fun y hy => ?_⟩
    obtain ⟨x,c,r⟩ := word a onto lift (ConjugateLength.short gen length y hy)
    exact ⟨x,c.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),r⟩
  exact chain a e (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) room
end Growth.InnerAction
end
@[expose] public noncomputable section
namespace Growth.FiniteInner
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open BGT.LinearLength KernelCover InnerAction Real
variable [Fintype F] {Y : Finset F} {l p : ℕ}
theorem select (full : gen Y = ⊤) (bound : Nat.card F ≤ 2^l) :
    ∃ T ⊆ Y, gen T = ⊤ ∧ T.card ≤ l := by
  by_contra! h
  have larger (T : Finset F) (sub : T ⊆ Y) (size : T.card ≤ l) :
      gen T ≠ ⊤ := fun e => (h T sub e).not_ge size
  have build (j : ℕ) (le : j ≤ l) :
      ∃ T ⊆ Y, T.card ≤ j ∧ 2^j ≤ Nat.card (gen T) := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,by simp,by rw [pow_zero];exact Nat.card_pos⟩
    | succ j ih =>
      obtain ⟨T,t,u,v⟩ := ih (by omega)
      have e : ¬ ∀ z ∈ Y, z ∈ gen T := by
        intro all
        have b := gen_le.mpr all
        rw [full] at b
        exact larger T t (by omega) (top_unique b)
      push Not at e
      obtain ⟨z,a,b⟩ := e
      have grow : gen T < gen (insert z T) :=
        (gen_mono (subset_insert _ _)).lt_of_ne
          (fun r => b (r.symm ▸ BGT.Gap.letter (mem_insert_self _ _)))
      refine ⟨insert z T,insert_subset_iff.mpr ⟨a,t⟩,
        (card_insert_le _ _).trans (Nat.succ_le_succ u),?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ v).trans (double_of_lt grow)
  obtain ⟨T,t,u,v⟩ := build l le_rfl
  have e := double_of_lt (lt_top_iff_ne_top.mpr (larger T t u))
  rw [Subgroup.card_top] at e
  have pos : 0 < Nat.card F := Nat.card_pos
  omega

omit [Fintype F] in
theorem full_image (q : J →* F) (onto : Function.Surjective q)
    (full : gen X = ⊤) : gen (X.image q) = ⊤ := by
  rw [gen_image,full,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr onto]
end Growth.FiniteInner
end
@[expose] public noncomputable section
namespace Growth.FiniteInner
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open BGT.LinearLength KernelCover InnerAction Real
variable [Fintype F] {Y : Finset F} {l p : ℕ}
theorem series (a : Mark L X R A) (onto : Function.Surjective q) (cen : q.ker ≤ center J)
    (bound : Nat.card F ≤ 2^l)
    (length : 16*(l:ℝ)*log (2*(Fintype.card F:ℝ)) ≤ p)
    (room : ∀ z, L z ≤ 3*((p+1)*(R+2*A)) → z ∈ B) :
    SeriesAt B (⊤ : Subgroup J) := by
  obtain ⟨T,t,u,v⟩ := select (full_image q onto a.gen) bound
  rcases subsingleton_or_nontrivial F with h|h
  · have b : Lifts L q ((p+1)*(R+2*A)) := by
      refine ⟨cen,fun y _ => ⟨1,by rw [a.metric.one];omega,h.elim _ _⟩⟩
    exact chain a b (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) room
  have ne : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at u
    simp [gen] at u
  let : Nonempty (↥T) := ne.to_subtype
  let s : T → F := Subtype.val
  have gen : GapRelation.Generates s := by
    have e : Set.range s = (T:Set F) := by ext; simp [s]
    unfold GapRelation.Generates
    rw [e]
    exact u
  have lifts : Generators q X s := fun i => mem_image.mp (t i.property)
  apply inner_series a onto cen lifts gen _ room
  rw [Fintype.card_coe]
  have b : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (by norm_num))
    (log_nonneg (by linarith))).trans length
end Growth.FiniteInner
end
@[expose] public noncomputable section
namespace Growth.FiniteInner
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 700000
variable {J : Type} [Group J] {F : Type} [Group F] {q : J →* F}
  {L : J → ℕ} {X B : Finset J} {R A m : ℕ} {x y z : J}
open BGT.LinearLength KernelCover InnerAction Real
variable [Fintype F] {Y : Finset F} {l p : ℕ}
def rankIndex (n : ℕ) := ⌈log (2*(n:ℝ)) / log 2⌉₊

def distance (n : ℕ) := ⌈16*(rankIndex n:ℝ)*log (2*(n:ℝ))⌉₊

theorem card (F : Type) [Group F] [Fintype F] :
    Nat.card F ≤ 2 ^ rankIndex (Fintype.card F) := by
  let n := Fintype.card F
  have pos : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have e := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.le_ceil (log (2*(n:ℝ))/log 2))
  have a := exp_le_exp.mpr e
  rw [exp_log (by positivity),exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)] at a
  have l : (n:ℝ) ≤ 2^rankIndex n := by unfold rankIndex;linarith
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast l

theorem finite (a : Mark L X R A) (onto : Function.Surjective q)
    (cen : q.ker ≤ center J)
    (room : ∀ z, L z ≤ 4*(distance (Fintype.card F)+1)*(R+2*A) → z ∈ B) :
    SeriesAt B (⊤ : Subgroup J) := by
  refine series a onto cen (card F) (p := distance (Fintype.card F)) (Nat.le_ceil _) ?_
  intro z hz
  apply room
  rw [mul_assoc]
  omega
end Growth.FiniteInner
end
@[expose] public noncomputable section
namespace Growth.AmbientInner
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
open KernelCover InnerAction FiniteInner
set_option maxHeartbeats 690000
variable {Γ : Type} [Group Γ] {H : Subgroup Γ} {X : Finset H} {L : Γ → ℕ}
  {A R : ℕ} {B : Finset Γ}
def Short (L : Γ → ℕ) (H : Subgroup Γ) (A : ℕ) :=
  ∀ h : H, ∃ g : Γ, L g ≤ A ∧
    ∀ x : H, (h:Γ)*x.val*(h:Γ)⁻¹ = g*x.val*g⁻¹

theorem mark (l : KernelCover.Metric L) (full : gen X = ⊤)
    (small : ∀ x ∈ X, L (x:Γ) ≤ R) (inner : Short L H A) :
    Mark (fun z : H => L z.val) X R A := by
  refine ⟨⟨l.one,fun x y => l.mul x.val y.val,fun x => l.inv x.val⟩,full,small,?_⟩
  intro h x
  obtain ⟨g,p,e⟩ := inner h
  change L (h.val*x.val*h.val⁻¹) ≤ L x.val+2*A
  rw [e]
  linarith only [l.mul (g*x.val) g⁻¹,l.mul g x.val,p,l.inv g]

theorem lift (H : Subgroup Γ) {D : Finset H} (s : SeriesAt D (⊤ : Subgroup H))
    (sub : ∀ x ∈ D, x.val ∈ B) : SeriesAt B H := by
  have a := s.map H.subtype
  rw [← MonoidHom.range_eq_map,range_subtype] at a
  apply a.mono
  intro y hy
  obtain ⟨x,xs,rfl⟩ := mem_image.mp hy
  exact sub x xs
end Growth.AmbientInner
end
@[expose] public noncomputable section
namespace Growth.AmbientInner
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
open KernelCover InnerAction FiniteInner
set_option maxHeartbeats 690000
variable {Γ : Type} [Group Γ] {H : Subgroup Γ} {X : Finset H} {L : Γ → ℕ}
  {A R : ℕ} {B : Finset Γ}
theorem series [Finite (H ⧸ center H)] (l : KernelCover.Metric L) (full : gen X = ⊤)
    (small : ∀ x ∈ X, L (x:Γ) ≤ R) (inner : Short L H A)
    (room : ∀ z, L z ≤ 4*(distance (Nat.card (H ⧸ center H))+1)*(R+2*A) → z ∈ B) :
    SeriesAt B H := by
  let := Fintype.ofFinite (H ⧸ center H)
  let D := B.preimage H.subtype (fun _ _ _ _ e => Subtype.ext e)
  have c : (QuotientGroup.mk' (center H)).ker ≤ center H :=
    (QuotientGroup.ker_mk' _).le
  have h : SeriesAt D (⊤ : Subgroup H) := by
    apply FiniteInner.finite (mark l full small inner) (QuotientGroup.mk'_surjective _) c
    intro z p
    exact mem_preimage.mpr (room _ (by rw [Nat.card_eq_fintype_card];exact p))
  exact lift H h (fun x hx => mem_preimage.mp hx)
end Growth.AmbientInner
end
@[expose] public noncomputable section
namespace Growth.LengthSections
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
structure Room (L : J → ℕ) (B : Finset J) (w t : ℕ) : Prop where
  metric : KernelCover.Metric L
  steps : 0 < t
  ball : ∀ x, L x ≤ w*t → x ∈ B
  count : B.card < 2^t

theorem Room.short (h : Room L B w t) {x : J} (e : L x ≤ w) : x ∈ B :=
  h.ball _ (e.trans (Nat.le_mul_of_pos_right _ h.steps))

theorem stabilizes (h : Room L B w t) (C : ℕ → Finset J)
    (mono : ∀ i < t, C i ⊆ C (i+1))
    (size : ∀ i ≤ t, ∀ x ∈ C i, L x ≤ w) :
    ∃ i < t, gen (C (i+1)) ≤ gen (C i) := by
  by_contra! f
  have aux (i : ℕ) (hi : i ≤ t) : ∃ F : Finset J,
      (∀ x ∈ F, x ∈ gen (C i)) ∧ (∀ x ∈ F, L x ≤ w*i) ∧ F.card = 2^i := by
    induction i with
    | zero => exact ⟨{1},by simp,by simp [h.metric.one],by simp⟩
    | succ i ih =>
      obtain ⟨F,a,b,c⟩ := ih (by omega)
      obtain ⟨x,hx,out⟩ : ∃ x ∈ C (i+1), x ∉ gen (C i) := by
        by_contra! bad
        exact f i hi (gen_le.mpr bad)
      have l := gen_mono (mono i hi)
      refine ⟨F ∪ F.image (fun y => x*y),?_,?_,?_⟩
      · intro z hz
        rcases mem_union.mp hz with s|s
        · exact l (a _ s)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp s
        exact (gen _).mul_mem (BGT.Gap.letter hx) (l (a _ hy))
      · intro z hz
        rw [Nat.mul_succ]
        rcases mem_union.mp hz with s|s
        · exact (b _ s).trans (Nat.le_add_right _ _)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp s
        linarith only [size _ hi x hx,b _ hy,h.metric.mul x y]
      rw [extend_code out a,c,pow_succ']
  obtain ⟨F,_,b,c⟩ := aux t le_rfl
  have le : F ⊆ B := fun x hx => h.ball _ (b _ hx)
  exact (not_le.mpr h.count) (c ▸ card_le_card le)
end Growth.LengthSections
end
@[expose] public noncomputable section
namespace Growth.LengthSections
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
def cut (L : J → ℕ) (B : Finset J) (D : Subgroup J) (r : ℕ) : Finset J :=
  B.filter (fun x => x ∈ D ∧ L x ≤ r)

theorem from_cut {x : J} {r : ℕ} (h : x ∈ cut L B D r) :
    x ∈ D ∧ L x ≤ r := (mem_filter.mp h).2

theorem to_cut (h : Room L B w t) {r : ℕ} (p : r ≤ w)
    {x : J} (e : x ∈ D) (l : L x ≤ r) : x ∈ cut L B D r :=
  mem_filter.mpr ⟨h.short (l.trans p),e,l⟩

def maxLength (R A t : ℕ) := 2*R+2*(t+1)*A

theorem radius {i : ℕ} (hi : i ≤ t) : maxLength R A i ≤ maxLength R A t := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right A
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hi))) _

theorem advance (R A i : ℕ) : maxLength R A (i+1) = maxLength R A i+2*A := by
  unfold maxLength
  ring

theorem interval (h : Room L B (maxLength R A t) t) (D : Subgroup J) :
    ∃ r, 2*R+2*A ≤ r ∧ r+2*A ≤ maxLength R A t ∧
      gen (cut L B D (r+2*A)) ≤ gen (cut L B D r) := by
  let C (i : ℕ) := cut L B D (maxLength R A i)
  obtain ⟨i,p,q⟩ := stabilizes h C
    (fun _ hi x hx => to_cut h (radius hi) (from_cut hx).1
      ((from_cut hx).2.trans (radius (Nat.le_succ _))))
    (fun _ hi _ hx => (from_cut hx).2.trans (radius hi))
  have e := radius (R := R) (A := A) (Nat.zero_le i)
  have f := radius (R := R) (A := A) (show i+1 ≤ t from p)
  unfold C at q
  rw [advance] at f q
  exact ⟨_,by simpa [maxLength] using e,f,q⟩
end Growth.LengthSections
end
@[expose] public noncomputable section
namespace Growth.ActionRange
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections
def Full (τ : G →* MulAut J) : Prop := ∀ z : J, ∃ g, τ g = MulAut.conj z

def Stable (τ : G →* MulAut J) (H : Subgroup J) : Prop :=
  ∀ g, ∀ x ∈ H, τ g x ∈ H

def Move (L : J → ℕ) (τ : G →* MulAut J) (A : ℕ) (g : G) : Prop :=
  ∀ x, L (τ g x) ≤ L x+2*A

def Source (τ : G →* MulAut J) (K : Subgroup G) : Subgroup J :=
  (K.map τ).comap MulAut.conj

theorem mem_source {x : J} :
    x ∈ Source τ K ↔ ∃ g ∈ K, τ g = MulAut.conj x := Iff.rfl

theorem transport (φ : MulAut J) (z : J) :
    MulAut.conj (φ z) = φ*MulAut.conj z*φ⁻¹ := by
  ext y
  simp only [MulAut.conj_apply,MulAut.mul_apply,map_mul,map_inv,MulAut.apply_inv_self]

theorem source_stable [h : K.Normal] (τ : G →* MulAut J) :
    Stable τ (Source τ K) := by
  intro g x hx
  obtain ⟨k,hk,e⟩ := mem_source.mp hx
  exact mem_source.mpr ⟨_,h.conj_mem k hk g,by rw [map_mul,map_mul,map_inv,e,transport]⟩

theorem difference [h : K.Normal] (f : Full τ) {g : G} (hg : g ∈ K) (x : J) :
    τ g x*x⁻¹ ∈ Source τ K := by
  obtain ⟨z,hz⟩ := f x
  refine mem_source.mpr ⟨g*(z*g⁻¹*z⁻¹),K.mul_mem hg (h.conj_mem _ (K.inv_mem hg) _),?_⟩
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,hz,map_mul,map_inv,transport]
  group
end Growth.ActionRange
end
@[expose] public noncomputable section
namespace Growth.ActionRange
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections
theorem Stable.normal (f : Full τ) (s : Stable τ H) : H.Normal := by
  constructor
  intro x hx y
  obtain ⟨g,r⟩ := f y
  have u := s g x hx
  rw [r,MulAut.conj_apply] at u
  exact u

theorem by_generators (a : Alphabet S) (b : gen S = ⊤)
    (h : ∀ g ∈ S, ∀ x ∈ U, τ g x ∈ gen U) : Stable τ (gen U) := by
  have aux (g : G) (hg : g ∈ S) :
      gen U ≤ (gen U).comap (τ g).toMonoidHom := gen_le.mpr (h _ hg)
  intro g x hx
  have y : g ∈ gen S := b.symm ▸ mem_top _
  obtain ⟨n,p⟩ := a.to_word y
  clear y
  induction n generalizing g x with
  | zero =>
    rw [pow_zero,mem_one] at p
    rwa [p,map_one,MulAut.one_apply]
  | succ n ih =>
    rw [pow_succ] at p
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp p
    rw [map_mul,MulAut.mul_apply]
    exact ih u (τ v x) (aux v hv hx) hu
end Growth.ActionRange
end
@[expose] public noncomputable section
namespace Growth.ActionRange
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections
structure Section (L : J → ℕ) (τ : G →* MulAut J) (K : Subgroup G)
    (R A t : ℕ) (U : Finset J) : Prop where
  range : gen U ≤ Source τ K
  stab : Stable τ (gen U)
  short : ∀ x ∈ U, L x ≤ maxLength R A t
  seed : ∀ x ∈ Source τ K, L x ≤ 2*R+2*A → x ∈ U

theorem choose [K.Normal] (room : Room L B (maxLength R A t) t)
    (a : Alphabet S) (b : gen S = ⊤) (mov : ∀ g ∈ S, Move L τ A g) :
    ∃ U, Section L τ K R A t U := by
  obtain ⟨r,lo,hi,e⟩ := interval room (Source τ K)
  refine ⟨cut L B (Source τ K) r,gen_le.mpr (fun _ hx => (from_cut hx).1),?_,
    fun _ hx => (from_cut hx).2.trans (by omega),?_⟩
  · apply by_generators a b
    intro g hg x hx
    apply e
    exact BGT.Gap.letter (to_cut room hi (source_stable τ g x (from_cut hx).1)
      ((mov g hg x).trans (Nat.add_le_add_right (from_cut hx).2 _)))
  intro x hx p
  exact to_cut room (by omega) hx (p.trans lo)
end Growth.ActionRange
end
@[expose] public noncomputable section
namespace Growth.CentralMovement
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange
variable {g : G} {X : Finset J} {r : ℕ}
def Fixed (τ : G →* MulAut J) (H : Subgroup J) (g : G) : Prop :=
  ∀ z ∈ H, τ g z = z

def Clear (L : J → ℕ) (H : Subgroup J) (r : ℕ) : Prop :=
  ∀ z ∈ H, L z ≤ r → (∀ y ∈ H, z*y = y*z) → z = 1

structure Base (L : J → ℕ) (τ : G →* MulAut J) (X : Finset J) (R : ℕ) : Prop where
  metric : KernelCover.Metric L
  full : Full τ
  gens : gen X = ⊤
  short : ∀ z ∈ X, L z ≤ R

theorem fixed_of_generators (h : ∀ z ∈ X, τ g z = z) : Fixed τ (gen X) g := by
  intro z hz
  unfold gen at hz
  induction hz using Subgroup.closure_induction with
  | mem x hx => exact h _ hx
  | one => exact map_one _
  | mul _ _ _ _ a b => rw [map_mul,a,b]
  | inv _ _ a => rw [map_inv,a]

theorem moved (b : Base L τ X R) (n : τ g ≠ 1) : ∃ z ∈ X, τ g z ≠ z := by
  by_contra! h
  apply n
  ext z
  exact fixed_of_generators h _ (by rw [b.gens];exact mem_top z)

theorem short_difference (d : KernelCover.Metric L) (h : Move L τ A g)
    {z : J} (p : L z ≤ R) : L (τ g z*z⁻¹) ≤ 2*R+2*A := by
  linarith only [p,d.mul (τ g z) z⁻¹,h z,d.inv z]

theorem seed [K.Normal] (b : Base L τ X R) (a : Section L τ K R A t U)
    (hg : g ∈ K) (n : τ g ≠ 1) (h : Move L τ A g) :
    ∃ z ∈ X, τ g z*z⁻¹ ∈ U ∧ τ g z*z⁻¹ ≠ 1 ∧ L (τ g z*z⁻¹) ≤ 2*R+2*A := by
  obtain ⟨z,hz,v⟩ := moved b n
  have p := short_difference b.metric h (b.short _ hz)
  exact ⟨z,hz,a.seed _ (difference b.full hg _) p,
    fun e => v (mul_inv_eq_one.mp e),p⟩
end Growth.CentralMovement
end
@[expose] public noncomputable section
namespace Growth.CentralMovement
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange
variable {g : G} {X : Finset J} {r : ℕ}
theorem central (st : Stable τ H) (f : Full τ) (h : Fixed τ H g)
    (z : J) (y : J) (hy : y ∈ H) : (τ g z*z⁻¹)*y = y*(τ g z*z⁻¹) := by
  have n := st.normal f
  have a := h _ (n.conj_mem y hy z⁻¹)
  rw [inv_inv,map_mul,map_mul,map_inv,h y hy] at a
  calc
    _ = τ g z*(z⁻¹*y*z)*z⁻¹ := by group
    _ = _ := by rw [← a];group

theorem detected [K.Normal] (b : Base L τ X R) (a : Section L τ K R A t U)
    (hg : g ∈ K) (n : τ g ≠ 1) (h : Move L τ A g)
    (clear : Clear L (gen U) r) (bound : 2*R+2*A ≤ r) :
    ¬Fixed τ (gen U) g := by
  obtain ⟨z,_,v,ne,p⟩ := seed b a hg n h
  exact fun f => ne (clear _ (BGT.Gap.letter v) (p.trans bound) (central a.stab b.full f z))

theorem commutes {z : J} (h : Commute (τ g) (MulAut.conj z)) (y : J) :
    (τ g z*z⁻¹)*y = y*(τ g z*z⁻¹) := by
  have e : MulAut.conj (τ g z*z⁻¹) = 1 := by
    rw [map_mul,map_inv,transport,h.eq]
    group
  have v := DFunLike.congr_fun e y
  rw [MulAut.conj_apply,MulAut.one_apply] at v
  exact mul_inv_eq_iff_eq_mul.mp v
end Growth.CentralMovement
end
@[expose] public noncomputable section
namespace Growth.CentralMovement
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange
variable {g : G} {X : Finset J} {r : ℕ}
theorem factors (b : Base L τ X R) (a : Section L τ K R A t U)
    (h : Move L τ A g) (c : ∀ k ∈ K, Commute g k)
    (clear : Clear L ⊤ r) (bound : 2*maxLength R A t+2*A ≤ r) :
    Fixed τ (gen U) g := by
  apply fixed_of_generators
  intro z hz
  obtain ⟨k,hk,v⟩ := mem_source.mp (a.range (BGT.Gap.letter hz))
  apply mul_inv_eq_one.mp
  exact clear _ (mem_top _) ((short_difference b.metric h (a.short _ hz)).trans bound)
    (fun y _ => commutes (g := g) (τ := τ) (z := z) (by rw [← v];exact (c k hk).map τ) y)

theorem not_abelian [K.Normal] (b : Base L τ X R) (a : Section L τ K R A t U)
    (hg : g ∈ K) (n : τ g ≠ 1) (h : Move L τ A g)
    (c : ∀ x ∈ K, ∀ y ∈ K, Commute x y)
    (clear₀ : Clear L ⊤ r) (clear : Clear L (gen U) r)
    (bound : 2*maxLength R A t+2*A ≤ r) : False := by
  have p : 2*R ≤ maxLength R A t := Nat.le_add_right ..
  exact detected b a hg n h clear (by omega) (factors b a h (c g hg) clear₀ bound)
end Growth.CentralMovement
end
@[expose] public noncomputable section
namespace Growth.RestrictInner
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange CentralMovement
variable {g : G} {X : Finset J} {r : ℕ}
def restrict (s : Stable τ H) : G →* MulAut H where
  toFun g :=
    { toFun := fun x => ⟨τ g x.val,s g x.val x.property⟩
      invFun := fun x => ⟨τ g⁻¹ x.val,s _ x.val x.property⟩
      left_inv := fun x => Subtype.ext (show τ g⁻¹ (τ g x.val) = x.val by
        rw [map_inv,MulAut.inv_apply_self])
      right_inv := fun x => Subtype.ext (show τ g (τ g⁻¹ x.val) = x.val by
        rw [map_inv,MulAut.apply_inv_self])
      map_mul' := fun x y => Subtype.ext (map_mul (τ g) x.val y.val) }
  map_one' := by
    ext x
    change τ 1 x.val = x.val
    rw [map_one,MulAut.one_apply]
  map_mul' := by
    intro x y
    ext z
    change τ (x*y) z.val = τ x (τ y z.val)
    rw [map_mul,MulAut.mul_apply]

theorem trivial_iff (s : Stable τ H) : restrict s g = 1 ↔ Fixed τ H g := by
  constructor
  · intro e z hz
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨z,hz⟩ : H))
  intro e
  apply MulEquiv.ext
  exact fun z => Subtype.ext (e _ z.property)

theorem full_image (s : Stable τ H) (a : H ≤ Source τ K) :
    Full (K.map (restrict s)).subtype := by
  intro z
  obtain ⟨g,hg,e⟩ := mem_source.mp (a z.property)
  refine ⟨⟨restrict s g,mem_map_of_mem _ hg⟩,?_⟩
  apply MulEquiv.ext
  intro y
  apply Subtype.ext
  change τ g y.val = z.val*y.val*z.val⁻¹
  rw [e,MulAut.conj_apply]
end Growth.RestrictInner
end
@[expose] public noncomputable section
namespace Growth.RestrictInner
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange CentralMovement
variable {g : G} {X : Finset J} {r : ℕ}
theorem move_image (s : Stable τ H) (a : Move L τ A g)
    (v : restrict s g ∈ K.map (restrict s)) :
    Move (fun x : H => L x.val) (K.map (restrict s)).subtype A ⟨_,v⟩ :=
  fun x => a x.val

theorem nontrivial [K.Normal] (b : Base L τ X R) (a : Section L τ K R A t U)
    (hg : g ∈ K) (n : τ g ≠ 1) (h : Move L τ A g)
    (clear : Clear L (gen U) r) (bound : 2*R+2*A ≤ r) :
    K.map (restrict a.stab) ≠ ⊥ := by
  intro e
  have u := mem_map_of_mem (restrict a.stab) hg
  rw [e,mem_bot] at u
  exact detected b a hg n h clear bound ((trivial_iff a.stab).mp u)

theorem hidden_generators (M : Subgroup G) (Y : Finset G)
    (b : Base L τ X R) (a : Section L τ K R A t U)
    (eqn : gen Y = M)
    (mov : ∀ y ∈ Y, Move L τ A y) (c : ∀ y ∈ M, ∀ k ∈ K, Commute y k)
    (clear : Clear L ⊤ r) (bound : 2*maxLength R A t+2*A ≤ r) :
    M ≤ (restrict a.stab).ker := by
  rw [← eqn]
  apply gen_le.mpr
  intro y hy
  apply (trivial_iff a.stab).mpr
  exact factors b a (mov y hy) (c _ (by rw [← eqn];exact BGT.Gap.letter hy)) clear bound
end Growth.RestrictInner
end
@[expose] public noncomputable section
namespace Growth.RestrictInner
open BGT.Gap Finset Subgroup
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 760000
open KernelCover
variable {J G : Type} [Group J] [Group G]
  {L : J → ℕ} {U B : Finset J} {D H : Subgroup J}
  {R A t w : ℕ} {S : Finset G} {K : Subgroup G} {τ : G →* MulAut J}
open LengthSections ActionRange CentralMovement
variable {g : G} {X : Finset J} {r : ℕ}
def generators (U : Finset J) : Finset (gen U) :=
  U.preimage (gen U).subtype (fun _ _ _ _ e => Subtype.ext e)

theorem full_gen (U : Finset J) : gen (generators U) = ⊤ := by
  let V := gen (generators U)
  have a : gen U ≤ V.map (gen U).subtype :=
    gen_le.mpr fun x hx => ⟨⟨x,BGT.Gap.letter hx⟩,BGT.Gap.letter
      (show (⟨x,BGT.Gap.letter hx⟩ : gen U) ∈ generators U from mem_preimage.mpr hx),rfl⟩
  apply top_unique
  intro z _
  obtain ⟨y,hy,e⟩ := a z.property
  have l : y = z := Subtype.ext e
  exact l ▸ hy

theorem next (b : Base L τ X R) (a : Section L τ K R A t U) :
    Base (fun z : gen U => L z.val) (K.map (restrict a.stab)).subtype
      (generators U) (maxLength R A t) :=
  ⟨⟨b.metric.one,fun x y => b.metric.mul x.val y.val,fun x => b.metric.inv x.val⟩,
    full_image a.stab a.range,full_gen U,
    fun _ hx => a.short _ (mem_preimage.mp hx)⟩
end Growth.RestrictInner
end
