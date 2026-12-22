/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.IntervalGcdCost
public import PowerGap.IntervalSmallInitial
public import PowerGap.IntervalWordTest
public import PowerGap.PilotPrelude

/-! The average gcd loss remains small when the order exceeds the cutoff. -/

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

private theorem prod_restrict (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_power {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^14 ≤ 2^117760*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^14) (s := q.primeFactors)
      (fun p hp => divisor_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  apply Nat.mul_le_mul_right
  have u := Nat.mul_le_mul (prod_restrict q.primeFactors 512 70)
    (prod_restrict q.primeFactors 16384 5)
  rw [← pow_add] at u
  exact u

theorem divisor_price {t q r : ℕ} (big : 6000001 ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^63800) :
    r*q.divisors.card ≤ t^5000*q := by
  have c : (2:ℕ)^117760 ≤ t^6200 := calc
    _ ≤ (2:ℕ)^(19*6200) := Nat.pow_le_pow_right (by decide) (by decide : 117760 ≤ 19*6200)
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_trans (by decide : (2:ℕ)^19 ≤ 6000001) big) _
  apply le_of_pow_le_pow_left₀ (by decide : (14:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^13)*(2^117760*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 13]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_power hq.ne')
    _ ≤ (t^63800*q^13)*(t^6200*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Bounding the second moment of the powers at a stable weighted trace. -/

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

theorem weighted_divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^314362) :
    r*q.divisors.card ≤ t^311*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(48600*primeCutoff) ≤ t^945188 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 48600).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (4050:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^4049)*(2^(48600*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 4049]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^314362*q^4049)*(t^945188*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]


variable {M q r t : ℕ} {a b : ℝ}

private theorem weighted_step {j s : ℕ}
    (rr : r ≤ M) (h : q ∣ (j+1)*s ∨ s = M)
    (sp : 0 < s) (qp : 0 < q) (hp : 0 ≤ a) (bp : 0 ≤ b)
    (step : s*b ≤ r*a) :
    q*b ≤ ((q:ℝ)+r*(q.gcd (j+1):ℝ))*a := by
  rw [add_mul]
  rcases h with h|hs
  · have z := gcd_charge qp sp h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have z' : (q:ℝ) ≤ q.gcd (j+1)*(s:ℝ) := by exact_mod_cast z
    calc
      _ ≤ (q.gcd (j+1)*(s:ℝ))*b := mul_le_mul_of_nonneg_right z' bp
      _ ≤ _ := by
        rw [mul_assoc,mul_comm (r:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left step (by positivity)
  · subst M
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h' : (r:ℝ) ≤ s := by exact_mod_cast rr
    have l := step.trans (mul_le_mul_of_nonneg_right h' hp)
    exact mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left l (by exact_mod_cast sp : (0:ℝ) < s)) (by positivity)

set_option exponentiation.threshold 25000000

theorem weighted_total {L : ℕ} {W : ℕ → ℝ} {S : ℕ → ℕ} (big : 6000001 ≤ t) (scale : divisorBase ≤ t)
    (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M) (cap : r ≤ t^314362)
    (hp : 0 ≤ a) (wp : ∀ j ∈ range L, 0 ≤ W j)
    (sp : ∀ j ∈ range L, 0 < S j)
    (order : ∀ j ∈ range L, q ∣ (j+1)*S j ∨ S j = M)
    (gain : ∀ j ∈ range L, (S j:ℝ)*W j ≤ (r:ℝ)*(t*a)) :
    ∑ j ∈ range L, W j ≤ (L:ℝ)*((t:ℝ)^313*a) := by
  have tp : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have tp' : (1:ℝ) ≤ t := one_le_two.trans tp
  have t1 : (1:ℝ) ≤ (t:ℝ)^311 := one_le_pow₀ tp'
  have charge : 1+(t:ℝ)^311 ≤ (t:ℝ)^312 := by
    rw [show (312:ℕ) = 311+1 from rfl,pow_succ _ 311]
    exact (add_le_add_left t1 _).trans (by rw [← mul_two]; gcongr)
  have gc : ∑ j ∈ range L, (q.gcd (j+1):ℝ) ≤ q.divisors.card*(L:ℝ) := by
    exact_mod_cast gcd_total qp L
  have pr : (r:ℝ)*q.divisors.card ≤ (t:ℝ)^311*q := by
    exact_mod_cast weighted_divisor_limit scale qp rq cap
  apply le_of_mul_le_mul_left _ (by exact_mod_cast qp : (0:ℝ) < q)
  rw [mul_sum]
  refine (sum_le_sum fun j h => weighted_step rm (order j h)
    (sp j h) qp (mul_nonneg (by positivity) hp) (wp j h) (gain j h)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  calc
    _ ≤ ((L:ℝ)*q+r*(q.divisors.card*(L:ℝ)))*(t*a) := by gcongr
    _ = ((L:ℝ)*q+(r*q.divisors.card:ℝ)*L)*(t*a) := by rw [mul_assoc (r:ℝ)]
    _ ≤ ((L:ℝ)*q+((t:ℝ)^311*q)*L)*(t*a) := by gcongr
    _ = (q:ℝ)*L*(1+(t:ℝ)^311)*(t*a) := by ring
    _ ≤ (q:ℝ)*L*(t:ℝ)^312*(t*a) := by gcongr
    _ = _ := by rw [show (313:ℕ) = 312+1 from rfl,pow_succ _ 312]; ring

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A least positive order with a cutoff, for a local predicate closed under subtraction. -/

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

variable {M L : ℕ} {A : ℕ → Prop}

def orderSet (A : ℕ → Prop) (M : ℕ) : Finset ℕ :=
  insert M ((Icc 1 M).filter A)

def clipped (A : ℕ → Prop) (M : ℕ) : ℕ :=
  (orderSet A M).min' ⟨M,mem_insert_self _ _⟩

theorem clipped_mem : clipped A M = M ∨ (0 < clipped A M ∧ clipped A M ≤ M) ∧ A (clipped A M) := by
  have h : clipped A M ∈ orderSet A M := min'_mem _ _
  simpa [orderSet, Nat.succ_le_iff] using h

theorem clipped_pos (A : ℕ → Prop) (h : 0 < M) : 0 < clipped A M := by
  rcases (clipped_mem (A := A) (M := M)) with x|x
  · exact h.trans_eq x.symm
  exact x.1.1

theorem clipped_le (A : ℕ → Prop) (M : ℕ) : clipped A M ≤ M :=
  min'_le _ _ (mem_insert_self _ _)

theorem clipped_min {k : ℕ} (pos : 0 < k) (high : A k) :
    clipped A M ≤ k := by
  rcases le_total M k with l|l
  · exact (clipped_le A _).trans l
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,l⟩,high⟩))

theorem clipped_dvd (mp : 0 < M) (step : ∀ i ≤ M, ∀ j < i, A i → A j → A (i-j))
    {k : ℕ} (kp : 0 < k) (km : k ≤ M) (hk : A k) :
    clipped A M ∣ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have le : clipped A M ≤ k := clipped_min kp hk
    rcases le.eq_or_lt with e|l
    · exact dvd_of_eq e
    have p : 0 < clipped A M := clipped_pos A mp
    have h : A (clipped A M) :=
      (clipped_mem.resolve_left (show clipped A M ≠ M by omega)).2
    have a := ih (k-clipped A M) (by omega) (by omega) (by omega) (step k km _ l hk h)
    have g := dvd_add a (dvd_refl _)
    rwa [Nat.sub_add_cancel le] at g

theorem clipped_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A stable order-weighted trace controls the mean square on every shorter interval. -/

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

def localOrder (A : ℕ → Prop) (M k : ℕ) := clipped (fun i => A (k*i)) M

def quality (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ) :=
  (localOrder A M k:ℝ)*(W k)^2

theorem local_bound (A : ℕ → Prop) (M k : ℕ) : localOrder A M k ≤ M :=
  clipped_le _ _

theorem local_clear {k j : ℕ} (jp : 0 < j) (low : j < localOrder A M k) :
    ¬ A (k*j) := fun h => low.not_ge (clipped_min (A := fun i => A (k*i)) jp h)

theorem initial_order (clear : ∀ j, 0 < j → j ≤ M → ¬ A j) : localOrder A M 1 = M := by
  rcases (clipped_mem (A := fun i => A (1*i)) (M := M)) with a|a
  · exact a
  exact False.elim ((clear _ a.1.1 a.1.2) (by simpa using a.2))

theorem quality_le (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ)
    (l : 0 ≤ W k) (p : W k ≤ 1) : quality A W M k ≤ M := by
  have u : W k ^ 2 ≤ 1 := pow_le_one₀ l p
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) u).trans
    (by exact_mod_cast local_bound A M k)

theorem stable_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M) (ms : M ≤ t^314362)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1))^2 ≤ (L:ℝ)*((t:ℝ)^313*(W k)^2) := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (k*i)) mp step
  refine weighted_total (S := fun j => localOrder A M (k*(j+1))) big scale qp rq
    (local_bound A M k) ((local_bound A M k).trans ms) (sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  · intro j hj
    have a := gain j ((mem_range.mp hj).trans_le le)
    rw [quality,quality,mul_left_comm (t:ℝ)] at a
    exact a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A local maximum along a chain of powers and the integral trace exponent it determines. -/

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

variable {t M B : ℕ} {f : ℕ → ℝ}

theorem local_maximum (big : 2 ≤ t) (mp : 0 < M)
    (start : 1 < f 1) (cap : ∀ i, f i ≤ (t:ℝ)^B) :
    ∃ k, 0 < k ∧ k ≤ M^B ∧ f 1 ≤ f k ∧
      ∀ j < M, f (k*(j+1)) ≤ (t:ℝ)*f k := by
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  by_contra! bad
  have step (i : ℕ) (hi : i ≤ B) :
      ∃ k, 0 < k ∧ k ≤ M^i ∧ f 1 ≤ f k ∧ (t:ℝ)^i < f k := by
    induction i with
    | zero => exact ⟨1,by decide,by simp,le_rfl,by simpa using start⟩
    | succ i ih =>
      obtain ⟨k,p,l,v,u⟩ := ih (by omega)
      obtain ⟨j,hj,z⟩ := bad k p (l.trans (Nat.pow_le_pow_right mp (by omega))) v
      refine ⟨k*(j+1),by positivity,?_,?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul l hj
      · exact v.trans ((le_mul_of_one_le_left (by linarith) tp).trans z.le)
      · rw [pow_succ']
        exact (mul_lt_mul_of_pos_left u (by linarith)).trans z
  obtain ⟨k,_,_,_,lt⟩ := step B le_rfl
  exact lt.not_ge (cap k)

theorem choose_exponent {x : ℝ} (tp : 1 ≤ (t:ℝ)) {a b : ℕ}
    (bounds : a ≤ b) (lo : ((t:ℝ)^b)⁻¹ ≤ x) (hi : x ≤ ((t:ℝ)^a)⁻¹) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ ((t:ℝ)^v)⁻¹ ≤ x ∧ x ≤ ((t:ℝ)^(v-1))⁻¹ := by
  let S := (Icc a b).filter (fun i => ((t:ℝ)^i)⁻¹ ≤ x)
  have n : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds,le_rfl⟩,lo⟩⟩
  let v := S.min' n
  have h := mem_filter.mp (show v ∈ S from min'_mem _ _)
  obtain ⟨av,vb⟩ := mem_Icc.mp h.1
  refine ⟨v,av,vb,h.2,?_⟩
  rcases av.eq_or_lt with e|l
  · exact hi.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ tp (show v-1 ≤ a by omega)))
  by_contra! over
  have x : v-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,over.le⟩
  have : v ≤ v-1 := min'_le _ _ x
  omega

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The interval of tested powers shrinks as the selected trace increases. -/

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

variable {t B v M r : ℕ} {x : ℝ}

theorem score_lower (big : 6000001 ≤ t) (ht : t^(2*B+3) ≤ M)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    (t:ℝ)^3 ≤ (M:ℝ)*x^2 := by
  have p : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h : (t:ℝ)^(2*B+3) ≤ M := by exact_mod_cast ht
  refine le_trans ?_ (mul_le_mul h (pow_le_pow_left₀ (by positivity) start 2)
    (sq_nonneg _) (by positivity))
  rw [pow_add,mul_comm 2 B,pow_mul,inv_pow]
  field_simp
  exact le_rfl

theorem score_room (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹)
    (h : (t:ℝ)^3 ≤ r*x^2) : 2*t^(2*v) < r := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos hi 2)
    (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h'
  have d : 3+(v-1)*2 = 1+2*v := by omega
  rw [← pow_mul,← pow_add,d,pow_add,pow_one] at h'
  have l := (mul_lt_mul_of_pos_right tp (by positivity : (0:ℝ) < (t:ℝ)^(2*v))).trans_le h'
  exact_mod_cast l

theorem weighted_cost (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^313*x^2) ≤ (t:ℝ)^315 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

theorem score_floor (mp : 0 < M) (rm : r ≤ M)
    (pos : 0 ≤ x) (h : (M:ℝ)*(((t:ℝ)^B)⁻¹)^2 ≤ r*x^2) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  have a := le_of_mul_le_mul_left
    (h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast rm : (r:ℝ) ≤ M) (sq_nonneg _))) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) pos a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Select a power whose mean square costs at most a small fixed power of the base relative to its first trace. -/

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

theorem balanced_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*B+3) ≤ M) (ms : M ≤ t^314362)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^314362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^314362 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^314362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have init : (t:ℝ)^3 ≤ quality A W M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room start
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A W M i ≤ (t:ℝ)^314362 :=
    (quality_le _ _ _ _ (unit i).1 (unit i).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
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
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  exact (stable_powers big scale mp ms (by omega : t^(2*v) ≤ M)
    (step k kp km) gain).trans (weighted_cost big vp (unit k).1 vhi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Balance a power average even when the initial trace is very small. -/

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
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000


theorem quiet_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M)
    (ms : M ≤ t^314362) (le : L ≤ M)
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

theorem loud_quality (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^314361)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j) :
    ∃ k, 0 < k ∧ k ≤ M^314362 ∧ quality A W M 1 ≤ quality A W M k ∧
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
  have cap (k : ℕ) : g k ≤ (t:ℝ)^314361 :=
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The moment cutoff may be chosen independently of the trace exponent. -/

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
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000

theorem clipped_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : 2*t^L < M) (ms : M ≤ t^314361)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^314362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^314362 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^314362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(min (2*v) L) < localOrder A M k ∧
      ∑ j ∈ range (t^(min (2*v) L)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp : 0 < M := by omega
  have top := ms.trans (Nat.pow_le_pow_right p (by decide : 314361 ≤ 314362))
  by_cases high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j
  case neg =>
    have l := Nat.pow_le_pow_right p (min_le_right (2*B) L)
    have one : 1 ≤ M^314362 := one_le_pow₀ mp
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Clip the trace at the scalar threshold before maximizing the weighted fourth power. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! A product estimate for the sum of inverse square roots of divisors. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! A factor estimate and the cost of one interval of primes. -/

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
end BGT.Gap.Power.Rotations.Interval
end
