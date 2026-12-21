/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.PilotPrelude
public import PowerGap.ShorterBalancedTrace
public import PowerGap.ShorterCircleKernel
public import PowerGap.ShorterGapSpan
public import PowerGap.ShorterJetRoom
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterNearScalar
public import PowerGap.ShorterOrderEntropy
public import PowerGap.ShorterPartOrbit
public import PowerGap.ShorterSphericalCode

/-! Balance a power average even when the initial trace is very small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical
namespace Spectrum
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000


theorem quiet_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M)
    (ms : M ≤ t^691362) (le : L ≤ M)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ i ≤ M*M, ∀ j < i, A (1*i) → A (1*j) → A (1*(i-j)))
    (gain : ∀ j, 0 < j → j ≤ M → quality A W M j ≤ (t:ℝ)^3) :
    ∑ j ∈ range L, W (1*(j+1))^2 ≤ (t:ℝ)^315 := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (1*i)) mp step
  have hm : 0 < (M:ℝ) := by exact_mod_cast mp
  let a := (t:ℝ)^2 / M
  have ap : 0 ≤ a := by unfold a; positivity
  have e : (localOrder A M 1:ℝ)*(t*a) = (t:ℝ)^3 := by
    rw [initial_order clear]
    unfold a
    field_simp
  have m : (M:ℝ)*((t:ℝ)^313*a) = (t:ℝ)^315 := by
    unfold a
    rw [mul_left_comm,← mul_div_assoc,mul_div_cancel_left₀ _ hm.ne',← pow_add]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (by positivity)).trans_eq m)
  refine weighted_total (S := fun j => localOrder A M (1*(j+1))) big scale qp rq
    (local_bound A M 1) ((local_bound A M 1).trans ms) ap
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  intro j hj
  change quality A W M (1*(j+1)) ≤ (localOrder A M 1:ℝ)*(t*a)
  rw [e,one_mul]
  exact gain _ (by omega) ((mem_range.mp hj).trans_le le)

theorem loud_quality (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^691361)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j) :
    ∃ k, 0 < k ∧ k ≤ M^691362 ∧ quality A W M 1 ≤ quality A W M k ∧
      (t:ℝ)^3 ≤ quality A W M k ∧
      ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k := by
  obtain ⟨j,h,d,m⟩ := high
  obtain ⟨i,b,f⟩ := exists_max_image (Icc 1 M) (quality A W M)
    ⟨j,mem_Icc.mpr ⟨h,d⟩⟩
  obtain ⟨ip,im⟩ := mem_Icc.mp b
  let g := fun r => quality A W M (i*r)
  have tp : (1:ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have good : (t:ℝ)^3 ≤ g 1 := by
    unfold g
    rw [mul_one]
    exact m.trans (f j (mem_Icc.mpr ⟨h,d⟩))
  have cap (k : ℕ) : g k ≤ (t:ℝ)^691361 :=
    (quality_le _ _ _ _ (unit _).1 (unit _).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,l,z⟩ := local_maximum (by omega : 2 ≤ t) mp
    ((one_lt_pow₀ tp (by decide : (3:ℕ) ≠ 0)).trans_le good) cap
  refine ⟨i*k,Nat.mul_pos ip kp,(Nat.mul_le_mul im km).trans_eq (pow_succ' _ _).symm,?_,
    good.trans l,fun a q => ?_⟩
  · have v := f 1 (mem_Icc.mpr ⟨le_rfl,mp⟩)
    unfold g at l
    rw [mul_one] at l
    exact v.trans l
  rw [mul_assoc]
  exact z a q

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The moment cutoff may be chosen independently of the trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical
namespace Spectrum
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000

theorem clipped_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : 2*t^L < M) (ms : M ≤ t^691361)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^691362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^691362 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^691362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(min (2*v) L) < localOrder A M k ∧
      ∑ j ∈ range (t^(min (2*v) L)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp : 0 < M := by omega
  have top := ms.trans (Nat.pow_le_pow_right p (by decide : 691361 ≤ 691362))
  by_cases high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j
  case neg =>
    have l := Nat.pow_le_pow_right p (min_le_right (2*B) L)
    have one : 1 ≤ M^691362 := one_le_pow₀ mp
    refine ⟨1,by decide,one,B,ib,le_rfl,start,?_,?_⟩
    · rw [initial_order clear]
      omega
    have g (j : ℕ) (h : 0 < j) (x : j ≤ M) : quality A W M j ≤ (t:ℝ)^3 :=
      le_of_not_ge (fun z => high ⟨j,h,x,z⟩)
    exact quiet_powers big scale mp top (by omega) clear (step 1 (by decide) one) g
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  obtain ⟨k,kp,km,h,a,gain⟩ := loud_quality big mp ms unit high
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (unit k).1 (unit k).2 (n := 2)))
    exact_mod_cast z
  have one := local_clear (by decide : 0 < 1) (show 1 < localOrder A M k by omega)
  have small := low k kp km (by simpa using one) (local_clear (by decide) r)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (unit k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) start 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large small
  have vp : 0 < v := by omega
  have b := score_room big vp (unit k).1 vhi a
  have w := Nat.pow_le_pow_right p (min_le_left (2*v) L)
  refine ⟨k,kp,km,v,iv,vb,vlo,by omega,?_⟩
  have rm := local_bound A M k
  have y := stable_powers big scale mp top
    (show t^(min (2*v) L) ≤ M by omega) (step k kp km) gain
  refine y.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w)
    (by positivity)).trans (weighted_cost big vp (unit k).1 vhi))

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Clip the trace at the scalar threshold before maximizing the weighted fourth power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t I B : ℕ} {x : ℝ}

def clipSquare (t I : ℕ) (x : ℝ) := (t:ℝ)^I * min x ((t:ℝ)^I)⁻¹ ^ 2

theorem clip_le (tp : 0 < (t:ℝ)) (p : 0 ≤ x) :
    0 ≤ clipSquare t I x ∧ clipSquare t I x ≤ x := by
  let z := min x ((t:ℝ)^I)⁻¹
  have z0 : 0 ≤ z := le_min p (by positivity)
  have h : z ≤ ((t:ℝ)^I)⁻¹ := min_le_right _ _
  unfold clipSquare
  refine ⟨by positivity,?_⟩
  change (t:ℝ)^I * z^2 ≤ x
  calc
    _ ≤ (t:ℝ)^I * (z * ((t:ℝ)^I)⁻¹) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h z0) (by positivity)
    _ = z := by field_simp
    _ ≤ _ := min_le_left _ _

theorem clip_start (tp : 1 ≤ (t:ℝ)) (le : I ≤ B)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x := by
  have p : 0 < (t:ℝ) := zero_lt_one.trans_le tp
  have l := le_min start (inv_anti₀ (pow_pos p I) (pow_le_pow_right₀ tp le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) l 2) (pow_pos p I).le)
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem clip_floor (tp : 0 < (t:ℝ)) (le : I ≤ B) (p : 0 ≤ x)
    (low : ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) p
  apply le_of_mul_le_mul_left _ (pow_pos tp I)
  have u : 0 ≤ min x ((t:ℝ)^I)⁻¹ := le_min p (by positivity)
  refine le_trans ?_ (low.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ u (min_le_left _ _) 2) (pow_pos tp I).le))
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem root_tail (big : 6000001 ≤ t) {v : ℕ} (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^993*x^2) ≤ (t:ℝ)^995 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A product estimate for the sum of inverse square roots of divisors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ArithmeticFunction
open scoped zeta

private def invRoot : ArithmeticFunction ℝ where
  toFun d := (√(d:ℝ))⁻¹
  map_zero' := by simp

private theorem invRoot_mul (p q : ℕ) : invRoot (p*q) = invRoot p * invRoot q := by
  change (√((↑(p*q:ℕ)):ℝ))⁻¹ = (√(p:ℝ))⁻¹ * (√(q:ℝ))⁻¹
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),mul_inv]

private theorem invRoot_one : invRoot 1 = 1 := by
  change (√(↑(1:ℕ):ℝ))⁻¹ = 1
  simp

private theorem invRoot_pow (p j : ℕ) : invRoot (p^j) = ((√(p:ℝ))⁻¹)^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,invRoot_one]
  | succ j h => rw [pow_succ,pow_succ,invRoot_mul,h]; rfl

def rootFactor (p : ℕ) : ℝ := (1 - (√(p:ℝ))⁻¹)⁻¹

theorem root_gap {p : ℕ} (h : 2 ≤ p) : 0 < 1 - (√(p:ℝ))⁻¹ := by
  have z : 1 < √(p:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using (show (1:ℝ) < p by exact_mod_cast (by omega : 1 < p))
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ z)

theorem rootFactor_pos {p : ℕ} (h : 2 ≤ p) : 0 < rootFactor p :=
  inv_pos.mpr (root_gap h)

theorem root_factors {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ q.divisors, (√(a:ℝ))⁻¹ ≤ ∏ p ∈ q.primeFactors, rootFactor p := by
  have f : invRoot.IsMultiplicative := ⟨invRoot_one,fun {p q} _ => invRoot_mul p q⟩
  have g : (↑ζ * invRoot).IsMultiplicative := isMultiplicative_zeta.natCast.mul f
  change ∑ a ∈ q.divisors, invRoot a ≤ _
  rw [← coe_zeta_mul_apply,g.multiplicative_factorization _ hq.ne',Finsupp.prod,
    Nat.support_factorization]
  apply Finset.prod_le_prod₀
  · intro i _
    rw [coe_zeta_mul_apply]
    exact sum_nonneg fun a _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow prime]
  simp_rw [invRoot_pow]
  rw [rootFactor,← one_div (1 - (√(p:ℝ))⁻¹),le_div_iff₀ (root_gap prime.two_le),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A factor estimate and the cost of one interval of primes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {p m : ℕ} {s : Finset ℕ}

theorem root_factor_le {a : ℝ} (_hp : 2 ≤ p) (g : 1 < a) (le : a^2 ≤ p) :
    rootFactor p ≤ a/(a-1) := by
  have pos : 0 < a := by linarith only [g]
  have u := (Real.le_sqrt pos.le (Nat.cast_nonneg _)).mpr le
  have z := inv_anti₀ pos u
  have id : a/(a-1) = (1-a⁻¹)⁻¹ := by
    rw [show 1-a⁻¹ = (a-1)/a by field_simp]
    field_simp
  rw [id]
  have n : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ g)
  exact inv_anti₀ n (sub_le_sub_left z _)

def bandRatio (m : ℕ) : ℝ := (m:ℝ)/(↑(m-1:ℕ):ℝ)

theorem ratio_small (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m) :
    bandRatio m ^ m ≤ 4 := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  exact_mod_cast test

theorem ratio_one (g : 2 ≤ m) : 1 ≤ bandRatio m := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,le_div_iff₀ pos,one_mul]
  exact_mod_cast Nat.sub_le m 1

theorem ratio_le (g : 2 ≤ m) (le : m^2 ≤ p) :
    rootFactor p ≤ bandRatio m := by
  have h : 2 ≤ p := (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans le
  unfold bandRatio
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  exact root_factor_le h (by exact_mod_cast (by omega : 1 < m)) (by exact_mod_cast le)

theorem root_bound {c : ℝ} (g : 1 ≤ c)
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < m)
    (bound : ∀ p ∈ s, rootFactor p ≤ c) :
    ∏ p ∈ s, rootFactor p ≤ c ^ m := by
  have sub : s ⊆ range m := fun p hp => mem_range.mpr (l p hp)
  have card := card_le_card sub
  rw [card_range] at card
  refine (Finset.prod_le_prod₀ (fun p hp => (rootFactor_pos (h p hp)).le) bound).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ g card

theorem root_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (h : ∀ p ∈ s, m^2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*m) := by
  have r : ∀ p ∈ s, 2 ≤ p := fun p hp =>
    (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans (h p hp)
  have b := root_bound (ratio_one g) r l (fun p hp => ratio_le g (h p hp))
  refine b.trans ?_
  rw [show (2*m)^2 = m*(4*m) by ring,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (ratio_one g)) _) (ratio_small g test) (4*m)).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← mul_assoc]
  exact le_rfl

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The product over small primes is at most two to the power 2048. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {m : ℕ} {s : Finset ℕ}

theorem initial_band (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 4^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*4) := by
  have each (p) (hp : p ∈ s) : rootFactor p ≤ 4 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast h p hp
    exact (root_factor_le (a := 4/3) (h p hp) (by norm_num)
      (by linarith only [this])).trans (by norm_num)
  refine (root_bound (by norm_num : (1:ℝ) ≤ 4) h l each).trans ?_
  norm_num

theorem next_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (prev : ∀ r : Finset ℕ, (∀ p ∈ r, 2 ≤ p) → (∀ p ∈ r, p < m^2) →
      ∏ p ∈ r, rootFactor p ≤ (2:ℝ) ^ (8*m))
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*(2*m)) := by
  let a := s.filter (· < m^2)
  let b := s.filter (fun p => ¬ p < m^2)
  have u := prev a (fun p hp => h p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have z := root_band (s := b) g test
    (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
    (fun p hp => l p (mem_filter.mp hp).1)
  rw [← prod_filter_mul_prod_filter_not s (· < m^2), show 8*(2*m) = 8*m+8*m by omega,
    pow_add]
  exact mul_le_mul u z
    (prod_nonneg (fun p hp => (rootFactor_pos (h p (mem_filter.mp hp).1)).le)) (by positivity)

theorem below_8 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 8^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*8) :=
  next_band (m := 4) (by decide) (by decide)
    (fun _ => initial_band) h l

theorem below_16 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 16^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*16) :=
  next_band (m := 8) (by decide) (by decide)
    (fun _ => below_8) h l

theorem below_32 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 32^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*32) :=
  next_band (m := 16) (by decide) (by decide)
    (fun _ => below_16) h l

theorem below_64 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 64^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*64) :=
  next_band (m := 32) (by decide) (by decide)
    (fun _ => below_32) h l

theorem below_128 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 128^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*128) :=
  next_band (m := 64) (by decide) (by decide)
    (fun _ => below_64) h l

theorem below_256 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 256^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*256) :=
  next_band (m := 128) (by decide) (by decide)
    (fun _ => below_128) h l

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Bound the large prime factors and express the total loss in the working scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000 in
theorem large_factor {p : ℕ} (hp : 256^2 ≤ p) :
    rootFactor p ^ 2700 ≤ p := by
  have h := ratio_le (m := 256) (by decide) hp
  have l : 2 ≤ p := le_trans (by decide) hp
  refine (pow_le_pow_left₀ (rootFactor_pos l).le h 2700).trans ?_
  have pos : (0:ℝ) < ↑(256-1:ℕ) := by exact_mod_cast (by decide : 0 < 256-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  have u : (256:ℕ)^2700 ≤ 256^2*(256-1)^2700 := by decide
  exact_mod_cast u.trans (Nat.mul_le_mul_right _ hp)

set_option exponentiation.threshold 25000000

theorem large_product {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^1382924) (s : Finset ℕ) (sub : s ⊆ q.primeFactors)
    (h : ∀ p ∈ s, 256^2 ≤ p) : ∏ p ∈ s, rootFactor p ≤ (t:ℝ)^884 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2700:ℕ) ≠ 0) (by positivity)
  rw [← prod_pow,← pow_mul]
  have pos (p) (hp : p ∈ s) := rootFactor_pos (Nat.prime_of_mem_primeFactors (sub hp)).two_le
  refine (Finset.prod_le_prod₀ (fun p hp => pow_nonneg (pos p hp).le 2700)
    (fun p hp => large_factor (h p hp))).trans ?_
  have d : ∏ p ∈ s, p ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd q)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd qp d).trans (bound.trans
    (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1382924 ≤ 884*2700)))

theorem root_price {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^1382924) :
    ∑ a ∈ q.divisors, (√(a:ℝ))⁻¹ ≤ (t:ℝ)^992 := by
  let s := q.primeFactors
  have a := below_256 (s := s.filter (· < 256^2))
    (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    (fun _ hp => (mem_filter.mp hp).2)
  have b := large_product big qp bound (s.filter (fun p => ¬ p < 256^2))
    (filter_subset _ _) (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
  have h : (2:ℝ)^(8*256) ≤ (t:ℝ)^108 := by
    have step : (2:ℕ)^(8*256) ≤ t^108 := by
      refine (Nat.pow_le_pow_right (by decide) (by decide : 8*256 ≤ 19*108)).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_trans (by decide : 2^19 ≤ 6000001) big) _
    exact_mod_cast step
  refine (root_factors qp).trans ?_
  rw [← prod_filter_mul_prod_filter_not q.primeFactors (· < 256^2),
    show 992 = 108+884 from rfl,pow_add]
  exact mul_le_mul (a.trans h) b (prod_nonneg (fun p hp =>
    (rootFactor_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).le)) (by positivity)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Sum the square root of the order loss over successive powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000

variable {M q t r L : ℕ} {a b : ℝ}

theorem root_multiples {p : ℕ} (h : 0 < p) (L : ℕ) :
    ∑ j ∈ range L, (if p ∣ j+1 then √(p:ℝ) else 0) ≤ (√(p:ℝ))⁻¹*(L:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have g : (0:ℝ) < p := by exact_mod_cast h
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt g.le]
  exact_mod_cast Nat.div_mul_le_self L p

theorem root_gcd (big : 6000001 ≤ t) (qp : 0 < q) (bound : q ≤ t^1382924) (L : ℕ) :
    ∑ j ∈ range L, √(q.gcd (j+1):ℝ) ≤ (t:ℝ)^992*L := by
  calc
    _ ≤ ∑ j ∈ range L, ∑ r ∈ q.divisors, if r ∣ j+1 then √(r:ℝ) else 0 := by
      refine sum_le_sum (fun j _ => ?_)
      have d := Nat.gcd_dvd_right q (j+1)
      have a : q.gcd (j+1) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,qp.ne'⟩
      refine le_trans ?_ (single_le_sum (f := fun r => if r ∣ j+1 then √(r:ℝ) else 0)
        (fun r _ => by split <;> positivity) a)
      rw [ite_eq_left d]
    _ ≤ ∑ r ∈ q.divisors, (√(r:ℝ))⁻¹*(L:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun p h => root_multiples (Nat.pos_of_mem_divisors h) L
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (root_price big qp bound) (Nat.cast_nonneg _)

theorem root_charge {j s : ℕ} (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M)
    (sp : 0 < s) (h : q ∣ (j+1)*s ∨ s = M) (tp : 1 ≤ (t:ℝ))
    (ap : 0 ≤ a) (step : (s:ℝ)*b^2 ≤ t*(r*a^2)) :
    b ≤ √(q.gcd (j+1):ℝ)*((t:ℝ)*a) := by
  have d := Nat.gcd_pos_of_pos_left (j+1) qp
  have le : r ≤ q.gcd (j+1)*s := by
    rcases h with y|y
    · exact rq.trans (gcd_charge qp sp y)
    · rw [y]; exact rm.trans (Nat.le_mul_of_pos_left _ d)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast sp : (0:ℝ) < s)
  refine step.trans ?_
  have e : (r:ℝ) ≤ q.gcd (j+1)*(s:ℝ) := by exact_mod_cast le
  have f := mul_le_mul (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith only [tp])
    (mul_le_mul_of_nonneg_right e (sq_nonneg a)) (by positivity) (by positivity)
  exact f.trans (le_of_eq (by ring))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The fourth-power score implies a square-root loss on the average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

theorem bounded_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ q ≤ M*M ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,clipped_le _ _,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

set_option exponentiation.threshold 25000000

theorem root_average (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^691462)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (wp : 0 ≤ W k)
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1)) ≤ (L:ℝ)*((t:ℝ)^993*W k) := by
  obtain ⟨q,qp,lim,rq,div⟩ := bounded_orders (A := fun i => A (k*i)) mp step
  have bound : q ≤ t^1382924 := by
    rw [show 1382924 = 691462+691462 from rfl,pow_add]
    exact lim.trans (Nat.mul_le_mul ms ms)
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  calc
    _ ≤ ∑ j ∈ range L, √(q.gcd (j+1):ℝ)*((t:ℝ)*W k) := by
      refine sum_le_sum fun j hj => ?_
      have l := (mem_range.mp hj).trans_le le
      exact root_charge qp rq (local_bound A M k) (clipped_pos _ mp)
        (by simpa only [localOrder,mul_assoc] using div j l) tp wp (gain j l)
    _ ≤ (t:ℝ)^992*L*((t:ℝ)*W k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (root_gcd big qp bound L) (by positivity)
    _ = _ := by rw [show 993 = 992+1 from rfl,pow_succ _ 992]; ring

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Maximizing a clipped fourth power compensates for the square root of each common divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B I : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

set_option exponentiation.threshold 25000000

theorem fourth_trace (big : 6000001 ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*(2*B-I)+3) ≤ M) (ms : M ≤ t^691362)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^691362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^691362*(M*M) → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^691362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^995 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have tp₀ := zero_lt_one.trans_le tp'
  let Z (k : ℕ) := clipSquare t I (W k)
  have clip (i) : 0 ≤ Z i ∧ Z i ≤ W i := clip_le tp₀ (unit i).1
  have entry := clip_start tp' ib start
  have init : (t:ℝ)^3 ≤ quality A Z M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room entry
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A Z M i ≤ (t:ℝ)^691362 :=
    (quality_le _ _ _ _ (clip i).1 ((clip i).2.trans (unit i).2)).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (clip k).1 ((clip k).2.trans (unit k).2) (n := 2)))
    exact_mod_cast z
  have small (j : ℕ) (jp : 0 < j) (l : 2*j < localOrder A M k) :
      W (k*j) ≤ ((t:ℝ)^I)⁻¹ := by
    have jm := local_bound A M k
    refine low _ (Nat.mul_pos kp jp)
      (Nat.mul_le_mul km ((by omega : j ≤ M).trans (Nat.le_mul_of_pos_right _ mp)))
      (local_clear (M := M) jp (by omega)) ?_
    rw [mul_assoc]
    exact local_clear (M := M) (by omega) (by omega)
  have one : W k ≤ ((t:ℝ)^I)⁻¹ := by simpa using small 1 (by decide) (by omega)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    apply clip_floor tp₀ ib (unit k).1
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (clip k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) entry 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large one
  have vp : 0 < v := by omega
  have b := score_room big vp (clip k).1 ((clip k).2.trans vhi) a
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  have u := root_average big mp (ms.trans (Nat.pow_le_pow_right p (by decide : 691362 ≤ 691462)))
    (by omega : t^(2*v) ≤ M) (step k kp km) (clip k).1 gain
  apply le_of_mul_le_mul_left _ (pow_pos tp₀ I)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (t^(2*v)), Z (k*(j+1)) := by
      refine sum_congr rfl fun j hj => ?_
      have l := mem_range.mp hj
      simp only [Z,clipSquare]
      rw [min_eq_left (small (j+1) (by omega) (by omega))]
    _ ≤ _ := u.trans (by
      simp only [Z,clipSquare]
      rw [min_eq_left one,mul_left_comm ((t:ℝ)^993),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (root_tail big vp (unit k).1 vhi) (by positivity))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Choose a power with an interval of small scalar traces and a stronger bound for the mean squared real trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical



open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V W : Rot E} {J K : E →L[ℝ] E} {t e v j n k m L : ℕ}
variable [Nontrivial E]

open BGT.Gap.Power.Rotations.Shorter.Sketch.Spectrum
set_option exponentiation.threshold 25000000

def balancedLength (t v : ℕ) := t^(min (2*v) 691000)

theorem balancedLength_pos (big : 6000001 ≤ t) (v : ℕ) : 0 < balancedLength t v :=
  pow_pos (by omega) _

structure OpeningWord (t v : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop where
  lo : 1002 ≤ v
  hi : v ≤ 345016
  trace : invPower t v ≤ |tau (op W)|
  powers : ∀ j, 0 < j → j ≤ balancedLength t v → bias J (W^j) ≤ invPower t 1002
  squares : ∑ j ∈ range (balancedLength t v), tau (op (W^(j+1)))^2 ≤ (t:ℝ)^315

def testedLength (t : ℕ) := (t^691362)^691362 * (t^691362*t^691362)

theorem tested_fit (big : 6000001 ≤ t) (q j : ℕ) :
    testedLength t ≤ orbitLength t q j := by
  rw [testedLength,← pow_mul,← pow_add,← pow_add]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)).trans
    (orbit_poly big q j _ (by decide))

variable {D : Finset (Rot E)} {ε : ℝ}

theorem high_difference {idx : ℕ} (s : ScalarList J K) (a : Early D J ε (invPower t idx))
    (np : 0 ≤ ε) (tiny : ε ≤ 1/100) (ij : j < n)
    (m : W^n ∈ D) (v : W^j ∈ D)
    (x : 1/100 < bias J (W^n)) (y : 1/100 < bias J (W^j)) :
    1/100 < bias J (W^(n-j)) := by
  have w : 1-bias J ((W^j)⁻¹) ≤ ε^2 := by
    rw [bias_reverse s]
    exact a.upper _ v y
  have h := bias_step s np tiny (a.upper _ m x) w
  rwa [show W^n*(W^j)⁻¹ = W^(n-j) by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel ij.le]] at h

theorem weighted_word {idx : ℕ} (ul : 1002 ≤ idx) (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (s : ScalarList J K)
    (a : Early D J ε (invPower t idx)) (np : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (mem : ∀ j ≤ testedLength t, W^j ∈ D)
    {B : ℕ} (blo : idx ≤ B) (bhi : B ≤ 345016)
    (trace : invPower t B ≤ |tau (op W)|)
    (clear : ∀ j, 0 < j → j ≤ t^691362 → bias J (W^j) ≤ invPower t 1002) :
    ∃ k ≤ testedLength t, ∃ v, v ≤ B ∧ idx ≤ v ∧ OpeningWord t v J (W^k) := by
  let M := t^691361
  let A := fun i : ℕ => 1/100 < bias J (W^i)
  let f := fun i : ℕ => |tau (op (W^i))|
  have mp : 0 < M := pow_pos (by omega) _
  have pos : 0 < M*M := Nat.mul_pos mp mp
  have bound : M ≤ t^691362 := Nat.pow_le_pow_right (by omega) (by decide)
  have size : M^691362*(M*M) ≤ testedLength t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left bound _) (Nat.mul_le_mul bound bound)
  have word (k i : ℕ) (h : k ≤ M^691362) (u : i ≤ M*M) : W^(k*i) ∈ D :=
    mem _ ((Nat.mul_le_mul h u).trans size)
  have order (k : ℕ) (kp : 0 < k) (h : k ≤ M^691362) (i : ℕ) (u : i ≤ M*M)
      (j : ℕ) (l : j < i) (x : A (k*i)) (y : A (k*j)) : A (k*(i-j)) := by
    rw [Nat.mul_sub]
    exact high_difference s a np tiny (Nat.mul_lt_mul_of_pos_left l kp)
      (word k i h u) (word k j h (by omega)) x y
  have low (k : ℕ) (_ : 0 < k) (h : k ≤ M^691362*(M*M)) (x : ¬ A k) (y : ¬ A (k*2)) :
      f k ≤ ((t:ℝ)^idx)⁻¹ := by
    have b : bias J ((W^k)^2) ≤ 1/100 := by rw [← pow_mul]; exact le_of_not_gt y
    have g := a.low (mem k (h.trans size)) (le_of_not_gt x) b
    rw [← Nat.cast_pow]
    exact (Complex.abs_re_le_norm (ctau J (op (W^k)))).trans g
  have start : ((t:ℝ)^B)⁻¹ ≤ f 1 := by
    simp only [f,pow_one,← Nat.cast_pow]
    exact trace
  have first (j : ℕ) (jp : 0 < j) (le : j ≤ M) : ¬ A j :=
    not_lt_of_ge ((clear j jp (le.trans bound)).trans ((invPower_tiny big (by decide : 1 ≤ 1002)).trans
      (by norm_num)))
  obtain ⟨k,_,km,v,vl,vh,tr,r,c⟩ := clipped_trace (L:=691000) (A := A) (W := f)
    big scale (by omega : 0 < idx) blo
    ((Nat.mul_lt_mul_of_pos_right (by omega : 2 < t) (pow_pos (by omega) 691000)).trans_le
      ((pow_succ' t 691000).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
    (le_refl M) (fun _ => ⟨abs_nonneg _,(tau_bound _).trans (norm_op _)⟩)
    start first order (fun k kp km => low k kp (km.trans (Nat.le_mul_of_pos_right _ pos)))
  refine ⟨k,(km.trans (Nat.le_mul_of_pos_right _ pos)).trans size,v,vh,vl,ul.trans vl,vh.trans bhi,?_,?_,?_⟩
  · rwa [invPower,power,Nat.cast_pow]
  · intro j jp le
    change j ≤ t^(min (2*v) 691000) at le
    change 2*t^(min (2*v) 691000) < localOrder A M k at r
    have u := local_bound A M k
    have b := local_clear jp (by omega : j < localOrder A M k)
    have d := local_clear (by omega : 0 < j*2) (by omega : j*2 < localOrder A M k)
    rw [← pow_mul]
    refine le_trans ?_ (invPower_mono big ul)
    apply a.low (word k j km ((show j ≤ M by omega).trans (Nat.le_mul_of_pos_left _ mp))) (le_of_not_gt b)
    rw [← pow_mul,mul_assoc]
    exact le_of_not_gt d
  · simpa only [balancedLength,f,sq_abs,pow_mul] using c


end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
