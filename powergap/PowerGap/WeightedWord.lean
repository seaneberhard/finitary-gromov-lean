/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerClipped
public import PowerGap.FourthTrace
public import PowerGap.BalancedTrace
public import PowerGap.EarlyOrbit
public import PowerGap.LengthScales
public import PowerGap.BiasLoss

/-! Choose a power with an interval of small scalar traces and a stronger bound for the mean squared real trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

open BGT.Gap.Power.Rotations.Sketch.Spectrum
set_option exponentiation.threshold 25000000

def balancedLength (t v : ℕ) := t^(min (2*v) 762330)

theorem balancedLength_pos (big : 6000001 ≤ t) (v : ℕ) : 0 < balancedLength t v :=
  pow_pos (by omega) _

structure OpeningWord (t v : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop where
  lo : 1002 ≤ v
  hi : v ≤ 743816
  trace : invPower t v ≤ |tau (op W)|
  powers : ∀ j, 0 < j → j ≤ balancedLength t v → bias J (W^j) ≤ invPower t 1002
  squares : ∑ j ∈ range (balancedLength t v), tau (op (W^(j+1)))^2 ≤ (t:ℝ)^315

def testedLength (t : ℕ) := (t^762392)^762392 * (t^762392*t^762392)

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
    {B : ℕ} (blo : idx ≤ B) (bhi : B ≤ 743816)
    (trace : invPower t B ≤ |tau (op W)|)
    (clear : ∀ j, 0 < j → j ≤ t^762392 → bias J (W^j) ≤ invPower t 1002) :
    ∃ k ≤ testedLength t, ∃ v, v ≤ B ∧ idx ≤ v ∧ OpeningWord t v J (W^k) := by
  let M := t^762391
  let A := fun i : ℕ => 1/100 < bias J (W^i)
  let f := fun i : ℕ => |tau (op (W^i))|
  have mp : 0 < M := pow_pos (by omega) _
  have pos : 0 < M*M := Nat.mul_pos mp mp
  have bound : M ≤ t^762392 := Nat.pow_le_pow_right (by omega) (by decide)
  have size : M^762392*(M*M) ≤ testedLength t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left bound _) (Nat.mul_le_mul bound bound)
  have word (k i : ℕ) (h : k ≤ M^762392) (u : i ≤ M*M) : W^(k*i) ∈ D :=
    mem _ ((Nat.mul_le_mul h u).trans size)
  have order (k : ℕ) (kp : 0 < k) (h : k ≤ M^762392) (i : ℕ) (u : i ≤ M*M)
      (j : ℕ) (l : j < i) (x : A (k*i)) (y : A (k*j)) : A (k*(i-j)) := by
    rw [Nat.mul_sub]
    exact high_difference s a np tiny (Nat.mul_lt_mul_of_pos_left l kp)
      (word k i h u) (word k j h (by omega)) x y
  have low (k : ℕ) (_ : 0 < k) (h : k ≤ M^762392*(M*M)) (x : ¬ A k) (y : ¬ A (k*2)) :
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
  obtain ⟨k,_,km,v,vl,vh,tr,r,c⟩ := clipped_trace (L:=762330) (A := A) (W := f)
    big scale (by omega : 0 < idx) blo
    ((Nat.mul_lt_mul_of_pos_right (by omega : 2 < t) (pow_pos (by omega) 762330)).trans_le
      ((pow_succ' t 762330).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
    (le_refl M) (fun _ => ⟨abs_nonneg _,(tau_bound _).trans (norm_op _)⟩)
    start first order (fun k kp km => low k kp (km.trans (Nat.le_mul_of_pos_right _ pos)))
  refine ⟨k,(km.trans (Nat.le_mul_of_pos_right _ pos)).trans size,v,vh,vl,ul.trans vl,vh.trans bhi,?_,?_,?_⟩
  · rwa [invPower,power,Nat.cast_pow]
  · intro j jp le
    change j ≤ t^(min (2*v) 762330) at le
    change 2*t^(min (2*v) 762330) < localOrder A M k at r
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
end BGT.Gap.Power.Rotations
