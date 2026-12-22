/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalCircleDeficit
public import PowerGap.IntervalCoreCover
public import PowerGap.IntervalCountingBlock
public import PowerGap.IntervalFixedRange
public import PowerGap.IntervalGcdCost
public import PowerGap.IntervalJetRoom
public import PowerGap.IntervalJetSeparation
public import PowerGap.IntervalNearScalar
public import PowerGap.IntervalRootBand
public import PowerGap.IntervalSparseProjection
public import PowerGap.IntervalSphericalCode
public import PowerGap.IntervalSquareCount
public import PowerGap.PilotPrelude

/-! The product over small primes is at most two to the power 2048. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Bound the large prime factors and express the total loss in the working scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (bound : q ≤ t^628924) (s : Finset ℕ) (sub : s ⊆ q.primeFactors)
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
    (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 628924 ≤ 884*2700)))

theorem root_price {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^628924) :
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Sum the square root of the order loss over successive powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem root_gcd (big : 6000001 ≤ t) (qp : 0 < q) (bound : q ≤ t^628924) (L : ℕ) :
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The fourth-power score implies a square-root loss on the average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem root_average (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^314462)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (wp : 0 ≤ W k)
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1)) ≤ (L:ℝ)*((t:ℝ)^993*W k) := by
  obtain ⟨q,qp,lim,rq,div⟩ := bounded_orders (A := fun i => A (k*i)) mp step
  have bound : q ≤ t^628924 := by
    rw [show 628924 = 314462+314462 from rfl,pow_add]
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Maximizing a clipped fourth power compensates for the square root of each common divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (room : t^(2*(2*B-I)+3) ≤ M) (ms : M ≤ t^314362)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^314362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^314362*(M*M) → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^314362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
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
  have cap (i : ℕ) : quality A Z M i ≤ (t:ℝ)^314362 :=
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
  have u := root_average big mp (ms.trans (Nat.pow_le_pow_right p (by decide : 314362 ≤ 314462)))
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Choose a power with an interval of small scalar traces and a stronger bound for the mean squared real trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

open BGT.Gap.Power.Rotations.Interval.Sketch.Spectrum
set_option exponentiation.threshold 25000000

def balancedLength (t v : ℕ) := t^(min (2*v) 314300)

theorem balancedLength_pos (big : 6000001 ≤ t) (v : ℕ) : 0 < balancedLength t v :=
  pow_pos (by omega) _

structure OpeningWord (t v : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop where
  lo : 1002 ≤ v
  hi : v ≤ 210016
  trace : invPower t v ≤ |tau (op W)|
  powers : ∀ j, 0 < j → j ≤ balancedLength t v → bias J (W^j) ≤ invPower t 1002
  squares : ∑ j ∈ range (balancedLength t v), tau (op (W^(j+1)))^2 ≤ (t:ℝ)^315

def testedLength (t : ℕ) := (t^314362)^314362 * (t^314362*t^314362)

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
    {B : ℕ} (blo : idx ≤ B) (bhi : B ≤ 210016)
    (trace : invPower t B ≤ |tau (op W)|)
    (clear : ∀ j, 0 < j → j ≤ t^314362 → bias J (W^j) ≤ invPower t 1002) :
    ∃ k ≤ testedLength t, ∃ v, v ≤ B ∧ idx ≤ v ∧ OpeningWord t v J (W^k) := by
  let M := t^314361
  let A := fun i : ℕ => 1/100 < bias J (W^i)
  let f := fun i : ℕ => |tau (op (W^i))|
  have mp : 0 < M := pow_pos (by omega) _
  have pos : 0 < M*M := Nat.mul_pos mp mp
  have bound : M ≤ t^314362 := Nat.pow_le_pow_right (by omega) (by decide)
  have size : M^314362*(M*M) ≤ testedLength t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left bound _) (Nat.mul_le_mul bound bound)
  have word (k i : ℕ) (h : k ≤ M^314362) (u : i ≤ M*M) : W^(k*i) ∈ D :=
    mem _ ((Nat.mul_le_mul h u).trans size)
  have order (k : ℕ) (kp : 0 < k) (h : k ≤ M^314362) (i : ℕ) (u : i ≤ M*M)
      (j : ℕ) (l : j < i) (x : A (k*i)) (y : A (k*j)) : A (k*(i-j)) := by
    rw [Nat.mul_sub]
    exact high_difference s a np tiny (Nat.mul_lt_mul_of_pos_left l kp)
      (word k i h u) (word k j h (by omega)) x y
  have low (k : ℕ) (_ : 0 < k) (h : k ≤ M^314362*(M*M)) (x : ¬ A k) (y : ¬ A (k*2)) :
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
  obtain ⟨k,_,km,v,vl,vh,tr,r,c⟩ := clipped_trace (L:=314300) (A := A) (W := f)
    big scale (by omega : 0 < idx) blo
    ((Nat.mul_lt_mul_of_pos_right (by omega : 2 < t) (pow_pos (by omega) 314300)).trans_le
      ((pow_succ' t 314300).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
    (le_refl M) (fun _ => ⟨abs_nonneg _,(tau_bound _).trans (norm_op _)⟩)
    start first order (fun k kp km => low k kp (km.trans (Nat.le_mul_of_pos_right _ pos)))
  refine ⟨k,(km.trans (Nat.le_mul_of_pos_right _ pos)).trans size,v,vh,vl,ul.trans vl,vh.trans bhi,?_,?_,?_⟩
  · rwa [invPower,power,Nat.cast_pow]
  · intro j jp le
    change j ≤ t^(min (2*v) 314300) at le
    change 2*t^(min (2*v) 314300) < localOrder A M k at r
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A large separated family yields a relative word with a nonnegligible trace and simultaneous cancellation for a whole initial interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct BGT.Gap.Power.Rotations.Interval.Sketch.Spectrum

def openingAngle (e : ℕ) := min 210014 ((e+30-2579999)/2)

theorem screen_arithmetic_OpeningFamily {e : ℕ} (lo : 2579995 ≤ e) :
    4 ≤ (e - (Rotations.Interval.splitAt e + 10)) / 2 := by
  unfold Rotations.Interval.splitAt
  split <;> omega

theorem opening_angle_bound (e : ℕ) :
    min (e+1) 3000001 < 2579981+(openingAngle e+openingAngle e) := by
  unfold openingAngle
  have u := Nat.min_le_right (e+1) 3000001
  have l := Nat.min_le_left (e+1) 3000001
  rcases le_total 210014 ((e+30-2579999)/2) with h|h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt u (by decide)
  · rw [min_eq_right h]
    exact lt_of_le_of_lt l (by omega)

theorem SafeFamily.opening [DecidableEq (Rot E)] (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (guard : Common t D J S R) (b : NoStart t e D J) (le : startRadius t ≤ δ)
    (high : 2581978 ≤ e) (many : 2^(finrank ℝ E*t^2579986) < price S R δ) :
    ∃ V ∈ relatives S R, invPower t (openingAngle e+2) ≤ |tau (op V)| ∧ RawOpening t J V := by
  by_contra! bad
  apply many.not_ge
  apply guard.thin (j := 2579981) big scale s b le (by unfold Rotations.Interval.splitAt; split <;> omega)
  intro T sub thin
  have size : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^(min (e+1) 3000001) := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    rcases le_total (e+1) 3000001 with h|h
    · rw [min_eq_left h]
      exact scale.upto
    · rw [min_eq_right h]
      exact scale.max
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^314461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 2263200) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 318360)
    (by decide : 318360 < 318361)
  have safe : SafeFamily t D J T R := fun x hx y hy => p x (sub hx) y (sub hy)
  have deg := degree_price big (show openingPowers t ≤ t^314363 from le_rfl) (finrank ℝ E) 2263200
  have decay : (tower t 318360)⁻¹^(finrank ℝ E*t^2263200) ≤
      invPower t (openingAngle e+1)^(finrank ℝ E*t^2579981) := by
    refine le_trans ?_ (resonance_decay_at (a := 2263200) big (scale.large big) (by decide) (by unfold openingAngle; omega))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  refine w.card (i := openingAngle e) (j := 2579981) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) T R safe thin (fun x => point (R x))
    (fun x _ => point_unit _) scale.max size
    (by decide : 2+(2263200+314363+19) ≤ 2579981) (by omega) (by omega)
    (opening_angle_bound e)
    deg decay ?_
  intro x hx y hy ne
  rw [point,point,frame_pair]
  by_cases low : |tau (op ((R x)⁻¹*R y))| ≤ invPower t (openingAngle e+2)
  · exact Or.inl low
  have present : (R x)⁻¹ * R y ∈ relatives S R :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sub hx,sub hy⟩,rfl⟩
  have large : openingTrace t ≤ |tau (op ((R x)⁻¹*R y))| :=
    (invPower_mono big (by unfold openingAngle; omega : openingAngle e+2 ≤ 210016)).trans
      (not_le.mp low).le
  exact Or.inr ((SafePair.start_or_high (p x (sub hx) y (sub hy)) big b large).resolve_left
    (bad _ present (not_le.mp low).le))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A common word ball for the original family and for the conjugators in every early fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def openingSpan (t q : ℕ) :=
  2 * orbitLength t q (t^315502) * (openingPowers t * (2*arcLength t))

theorem Ready.gap_initial (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) : 2581978 ≤ e := by
  have := openIndex_range e
  have h := Ready.gap_rank (l := openIndex e) (n := t^315502) (q := q) scale p (by omega) none
  omega

theorem opening_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ t^315502) :
    2*orbitLength t q j ≤ openingSpan t q := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.opening_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q (t^315502)) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J V := by
  refine ⟨word_central p.left w,?_⟩
  intro n high
  have x : V^n ∈ ((relatives s₀ R)^m)^n := pow_mem_pow w
  rw [← pow_mul] at x
  exact pow_subset_pow_right (Ready.has_one p) (Nat.mul_le_mul le high) x

theorem Ready.safe_relatives (p : Ready big i h s₀ R J K) (q : ℕ) :
    SafeFamily t ((relatives s₀ R)^openingSpan t q) J s₀ R := by
  intro X hx Y hy
  have a : (R X)⁻¹ * R Y ∈ (relatives s₀ R)^1 := by
    rw [pow_one]
    exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  exact Ready.opening_safe p a (by rw [Nat.one_le_iff_ne_zero]; unfold orbitLength; positivity)

theorem Ready.safe_orbit (p : Ready big i h s₀ R J K) (step : j ≤ t^315502)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^openingSpan t q) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.opening_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! First-interval entropy plateau, before passing to later and finer resolutions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_width (big : 6000001 ≤ t) : startRadius t ≤ (weak big).ρ 0 := by
  change (tower t 39)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

theorem Ready.opening_word (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ relatives s₀ R, invPower t (openingAngle e+2) ≤ |tau (op W)| ∧ RawOpening t J W := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  apply SafeFamily.opening (Ready.safe_relatives p q) big arc p.units
    (Ready.common_family p (L := 2*orbitLength t q (t^315502)) le_rfl
      (by unfold orbitLength; positivity)) none (opening_width big)
    (Ready.gap_initial scale p none)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, openIndex e+2 ≤ v ∧ 2*v+2579999 ≤ e+34 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  obtain ⟨U,hu,sharp,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^315502)
  have mem (j : ℕ) (l : j ≤ testedLength t) : U^j ∈ (relatives s₀ R)^openingSpan t q := by
    have b := l.trans (tested_fit big q 0)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (pow_mem_pow hu)
  have idx := openIndex_range e
  obtain ⟨k,km,v,cap,lo,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le
    (arcThreshold_small big (le_trans (by decide) scale.lo)) mem
    (by unfold openingAngle openIndex; omega : openIndex e+2 ≤ openingAngle e+2) (by unfold openingAngle; omega) sharp u.2
  exact ⟨U^k,pow_subset_pow_right (Ready.has_one p) (km.trans (tested_fit big q 0))
    (pow_mem_pow hu),v,lo,(by unfold openingAngle at cap; omega),g⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A large score against a fixed net supplies a new starting word. The diameter alternative is impossible because each short translate would have a distinct image in the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem new_start {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2579809)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 3000001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (last_room big (t^32)) gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
