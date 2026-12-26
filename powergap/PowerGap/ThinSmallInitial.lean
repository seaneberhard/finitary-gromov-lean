/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.Cap
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.ThinPilotTwoAscents
public import PowerGap.TightRound

/-! Use successive disjoint intervals of word lengths. Each is long enough to pay for its own net entirely from the covering hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem no_design (t : ℕ) : ¬ DesignBlock t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,d⟩
  exact two_ascents p d (w := 30249) (by decide) (by decide) (by decide)

/-- An asymmetric packing bound, with no induction on the dimension. -/
theorem projected_packing {T u m : ℕ} (scale : divisorBase ≤ T) (le : T ≤ u)
    (mp : 0 < m) (dim : m ≤ T^900001) :
    CoveredProducts (2^(T^46600)) m (2^(m*u^878699)) (u^1778704) := by
  have b : 6000001 ≤ T := divisorBase_start.trans scale
  intro F _ _ _ _ W B
  exact rank_scale mp dim b le
    (no_ready (b.trans le) (scale.trans le) (fun r => no_design u (design_block r))) W B

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! A smaller average gcd loss at an explicit larger starting parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000

theorem cutoff_exists : ∃ x : ℕ, x = 2^4040 := ⟨_,rfl⟩
def primeCutoff : ℕ := Classical.choose cutoff_exists
theorem primeCutoff_eq : primeCutoff = 2^4040 := Classical.choose_spec cutoff_exists

/-- Keep the very large but explicit threshold out of kernel reduction. -/
theorem base_exists : ∃ x : ℕ, x = 6000001 + 2^primeCutoff := ⟨_,rfl⟩

def divisorBase : ℕ := Classical.choose base_exists

theorem divisorBase_eq : divisorBase = 6000001 + 2^primeCutoff :=
  Classical.choose_spec base_exists

theorem divisorBase_start : 6000001 ≤ divisorBase :=
  divisorBase_eq.symm ▸ Nat.le_add_right _ _

namespace Spectrum

theorem dividend_factor {p : ℕ} (prime : 2 ≤ p) (a : ℕ) :
    (a+1)^4040 ≤ (if p < primeCutoff then 2^48480 else 1) * p^a := by
  split
  · let r := a/4040
    have low : a+1 ≤ 2^12*2^r := by
      have u : a+1 ≤ 4040 * (r+1) := by unfold r; omega
      exact u.trans (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := r)))
    refine (Nat.pow_le_pow_left low 4040).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul]
    refine Nat.mul_le_mul (by rfl) ?_
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a 4040)).trans
      (Nat.pow_le_pow_left prime a)
  · rename_i big
    rw [one_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a) : a+1 ≤ 2^a) 4040).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (primeCutoff_eq.ge.trans (le_of_not_gt big)) _

private theorem count_minor_primes (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_degree {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^4040 ≤ 2^(48480*primeCutoff)*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^4040) (s := q.primeFactors)
      (fun p hp => dividend_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  exact Nat.mul_le_mul_right _ (count_minor_primes q.primeFactors primeCutoff 48480)

theorem divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^68600) :
    r*q.divisors.card ≤ t^201*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(48480*primeCutoff) ≤ t^743440 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 48480).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (4040:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^4039)*(2^(48480*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 4039]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^68600*q^4039)*(t^743440*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! A common lower cutoff for both packing arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

theorem divisorBase_log : 2^primeCutoff ≤ divisorBase := by
  rw [divisorBase_eq]
  exact Nat.le_add_left _ _

theorem primeCutoff_large : 2^64 ≤ primeCutoff := by
  rw [primeCutoff_eq]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem divisorBase_three : 6000003 ≤ divisorBase :=
  (by decide : 6000003 ≤ (2:ℕ)^24).trans ((Nat.pow_le_pow_right (by decide)
    ((by decide : 24 ≤ (2:ℕ)^64).trans primeCutoff_large)).trans divisorBase_log)

end Sketch
end BGT.Gap.Power.Rotations.Thin
end

/-! An independent shorter packing theorem covers all small starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

def PilotScale (u : ℕ) :=
  ∀ v ≥ u, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^900001 →
    CoveredProducts (2^(v^46600)) m (2^(m*x^878699)) (x^1778704)

variable {u e d i r b B v x y : ℕ}

theorem pilot_scale (base : divisorBase ≤ u) : PilotScale u := by
  have c : Pilot.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Pilot.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have q : Pilot.Sketch.divisorBase ≤ divisorBase := by
    rw [Pilot.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) c) _
  intro v h x hx m mp md
  exact Pilot.Sketch.projected_packing (q.trans (base.trans h)) hx mp md

def RapidScale (u : ℕ) :=
  ∀ v ≥ u, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^900001 →
    CoveredProducts (2^(v^46600)) m (2^(m*x^878699)) (x^1778704)

theorem rapid_scale (base : divisorBase ≤ u) : RapidScale u := by
  have c : Pilot.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Pilot.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have q : Pilot.Sketch.divisorBase ≤ divisorBase := by
    rw [Pilot.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) c) _
  intro v h x hx m mp md
  exact Pilot.Sketch.projected_packing (q.trans (base.trans h)) hx mp md

theorem pilot_compare (up : 0 < u) (top : v^300001 ≤ u^(r+1))
    (line : (r+1)*x ≤ 300001*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (300001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

variable {t : ℕ}
theorem pilot_fine (up : 0 < u) (xf : u^r ≤ v^300001)
    (line : x*300001 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (300001:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

theorem initial_compare (up : 0 < u) (top : v^900001 ≤ u^(r+1))
    (line : (r+1)*x ≤ 900001*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (900001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

variable {t : ℕ}
theorem initial_fine (up : 0 < u) (xf : u^r ≤ v^900001)
    (line : x*900001 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (900001:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

end Sketch
end BGT.Gap.Power.Rotations.Thin
end
