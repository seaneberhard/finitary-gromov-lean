/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctDiscRegular
public import PowerGap.SuccinctShieldedRule

/-! The radial first moment budget covers every screened test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

theorem left_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (p : ‖S‖ ≤ 1) (f : progression F) :
    Charge N (arcDebit h N ε) (fun z => fixedTests z N P S F) := by
  have d : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right p
  have a : Thin (adjoint S - adjoint (P*S)) (2*ε) := by
    rw [← map_sub]
    exact fun Z u => (d.adj Z u).trans (by linarith)
  have b (i : ℕ) : leftTest S F i-leftTest (P*S) F i = tau ((adjoint S-adjoint (P*S))*F i) := by
    rw [sub_mul,map_sub]
    rfl
  simpa only [fixedTests,pow_zero,mul_one] using arc_cost l f a b 0

theorem right_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε) (x : ‖X‖ ≤ 1)
    (p : ‖S‖ ≤ 1) (q : ‖A‖ ≤ 1) (f : progression F) :
    Charge N (2*arcDebit h N ε) (fun z => ∀ m ≤ N, variedTests z N P S A X F m) := by
  have v := tol_pos
  refine row_charge (R := fun m z => variedTests z N P S A X F m)
    (c := arcDebit h N ε) (by unfold arcDebit firstRate; positivity) ?_ _
  intro m
  have d : Thin (adjoint A*X^(m+1)*S-adjoint (P*A)*X^(m+1)*(P*S)) (2*ε) := by
    intro D h
    rw [tau_comm,sub_mul,map_sub,two_mul]
    exact two_trace_change u t p q h (pow_small x _)
  unfold variedTests
  refine arc_cost l f d ?_ m
  intro i
  rw [sub_mul,map_sub]
  rfl

theorem regular_arc (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (c : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Charge N (72*arcDebit h N ε) (regular N P J K X Y) := by
  have r := units4_bound c
  have a := alt_power_series x y
  have b := pure_power (mul_small y x)
  have d := pure_power (mul_small x y)
  have z := four_charge (fun i =>
    ((left_arc l t e (r i) b).and (left_arc l t e (r i) a)).and
      (four_charge (fun j =>
        (right_arc l u t e x (r i) (r j) a).and (right_arc l u t e x (r i) (r j) d))))
  exact z.mono (le_of_eq (by ring)) fun _ v => v
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Only test the error for prefixes already controlled by induction. The first two entries are always tested. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

def TightRows (A B : MomentGrid) (m k : ℕ) : Prop :=
  sizeTail A 0 k ≤ 1 ∧ sizeTail B 1 k ≤ 2 ∧
  sizeTail A m k ≤ 2^m ∧ sizeTail A (m+1) k ≤ 2^(m+1)

def StepMeets (L : ℕ) (ε : ℝ) (A B : MomentGrid) : Prop :=
  ∀ m ≤ L, ∀ k < L, k ≤ 1 ∨ TightRows A B m k →
    ∑ j ∈ range (k+1), ‖loopDefect A B m j‖ ≤ ε*2^m

theorem StepMeets.early (p : StepMeets L ε A B) (hi : 2 ≤ L) :
    Meets 2 ε A B := fun m h => p m (by omega) 1 hi (Or.inl le_rfl)

theorem StepMeets.triangular (p : StepMeets L ε A B) (a : A 0 0 = 1) (i : m ≤ L)
    (r : k+1 ≤ L) (t : TightRows A B m k) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e := p m i k r (Or.inr t)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An induction on controlled prefixes closes the two recurrences together. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

variable {b : Bool}

theorem mixed_tail_power (b : Bool) (m : ℕ) : mixedTail b m ≤ 2^m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | k+2 =>
    rw [mixedTail,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem tight_step (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k)
    (u : m+(k+1) ≤ L+1) : TightRows A B m k := by
  have f (i : ℕ) (h : i+k ≤ L+1) := (x i h).trans (mixed_tail_power _ _)
  refine ⟨by simpa using f 0 (by omega),?_,f _ (by omega),f _ (by omega)⟩
  simpa using (y 1 (by omega)).trans (mixed_tail_power _ _)

theorem MixedWithin.step_local (p : StepMeets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r (tight_step x y u)).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem local_recursion (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step_local p q a d x y l,MixedWithin.step_local r q d a y x l⟩

theorem local_summable (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (local_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Radial row polynomials for the two orders of the letters. The last endpoint is kept separate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def row (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) := poly N (A m) z - A m 0

def rowNext (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :=
  z*poly N (fun j => A m (j+1)) z

theorem endpoint (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :
    rowNext N A m z = row N A m z + A m N * z^N := by
  have d := poly_append 1 N (A m) z
  rw [add_comm 1,poly_succ,pow_one,show poly 1 (A m) z = A m 0 by simp [poly]] at d
  simp_rw [add_comm 1] at d
  unfold row rowNext
  linear_combination -d

theorem row_zero (p : 0 < N) (A : MomentGrid) (m : ℕ) : row N A m 0 = 0 := by
  rw [row,poly,sum_eq_single_of_mem 0 (mem_range.mpr p),pow_zero,mul_one,sub_self]
  intro i _ hi
  rw [zero_pow hi,mul_zero]

def Round (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ ≤ mixedTail b m

def Both (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  Round N A b z ∧ Round N A b (conj z)

def Bounded (A : MomentGrid) := ∀ m i, ‖A m i‖ ≤ 1

theorem Round.full (a : Round N A b z) (f : Bounded A) (d : m ≤ N) :
    ‖poly N (A m) z‖ ≤ 2*2^m := by
  have r := (norm_le_norm_sub_add (poly N (A m) z) (A m 0)).trans
    (add_le_add ((a m d).trans (mixed_tail_power _ _)) (f m 0))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

theorem Round.next (a : Round N A b z) (f : Bounded A) (d : m ≤ N) (u : ‖z‖ ≤ 1) :
    ‖rowNext N A m z‖ ≤ 2*2^m := by
  rw [endpoint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  have y := mul_le_of_le_one_right (norm_nonneg (A m N)) (pow_le_one₀ (norm_nonneg _) u (n := N))
  have r := add_le_add ((a m d).trans (mixed_tail_power _ _)) (y.trans (f m N))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A finite system of continuous inequalities can be propagated once every weak solution improves to a strict solution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

structure Fence (P Q : ℂ → Prop) : Prop where
  closed : IsClosed {z | P z}
  opened : IsOpen {z | Q z}
  include' : ∀ z, Q z → P z

variable {P Q P' Q' : ℂ → Prop}

theorem Fence.and (a : Fence P Q) (b : Fence P' Q') :
    Fence (fun z => P z ∧ P' z) (fun z => Q z ∧ Q' z) :=
  ⟨a.closed.inter b.closed,a.opened.inter b.opened,
    fun z v => ⟨a.include' z v.1,b.include' z v.2⟩⟩

theorem Fence.conjugate (a : Fence P Q) :
    Fence (fun z => P (conj z)) (fun z => Q (conj z)) :=
  ⟨a.closed.preimage Complex.continuous_conj,a.opened.preimage Complex.continuous_conj,
   fun z => a.include' (conj z)⟩

theorem Fence.travel (a : Fence P Q) (e : 0 ≤ ρ) (u : ℂ) (v : P 0)
    (r : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → P (s*u) → Q (s*u)) : P (ρ*u) := by
  let L : Set ℂ := (fun s : ℝ => (s:ℂ)*u) '' Set.Icc (0:ℝ) ρ
  have conn : IsPreconnected L :=
    isPreconnected_Icc.image _ ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have all : L ⊆ {z | Q z} ∪ {z | P z}ᶜ := by
    rintro _ ⟨s,⟨x,y⟩,rfl⟩
    by_cases h : P (s*u)
    · exact Or.inl (r s x y h)
    exact Or.inr h
  have init : (L ∩ {z | Q z}).Nonempty := by
    refine ⟨0,⟨0,⟨le_rfl,e⟩,by simp⟩,?_⟩
    simpa using r 0 le_rfl e (by simpa)
  have q := conn.subset_left_of_subset_union a.opened a.closed.isOpen_compl
    (Set.disjoint_left.mpr fun z h f => f (a.include' z h)) all init
  exact a.include' _ (q ⟨ρ,⟨e,le_rfl⟩,rfl⟩)

def StrictRound (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ < mixedTail b m

theorem round_fence (N : ℕ) (A : MomentGrid) (b : Bool) :
    Fence (Round N A b) (StrictRound N A b) := by
  have cont (m : ℕ) : Continuous (fun z => ‖row N A m z‖) := by
    unfold row poly
    fun_prop
  constructor
  · simp only [Round,Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le (cont m) continuous_const
  · have h : IsOpen (⋂ m ∈ range (N+1), {z | ‖row N A m z‖ < mixedTail b m}) :=
      isOpen_biInter_finset fun m _ => isOpen_lt (cont m) continuous_const
    simpa only [StrictRound,Set.ofPred_forall,mem_range,Nat.lt_succ_iff] using h
  exact fun _ f m u => (f m u).le

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! On the boundary of the bootstrap bounds the moment equation gives a strict improvement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def residual (N : ℕ) (A B : MomentGrid) (m : ℕ) (z : ℂ) :=
  poly N (A 0) z * rowNext N A m z - poly N (B 1) z * (z * poly N (A (m+1)) z)

theorem Round.head (r : Round N A b z) (a : MixedStart A b) (u : m+1 ≤ N) :
    ‖poly N (A (m+1)) z‖ ≤ mixedHead b m + mixedTail b (m+1) :=
  (norm_le_norm_sub_add _ (A (m+1) 0)).trans
    ((add_le_add (r _ u) (a.2 m)).trans_eq (add_comm _ _))

theorem advance_eq (a : A 0 0 = 1) (N m : ℕ) (B : MomentGrid) (z : ℂ) :
    row N A m z =
      (residual N A B m z - poly N (A 0) z*(A m N*z^N)) +
      poly N (B 1) z * (z*poly N (A (m+1)) z) - row N A 0 z * row N A m z := by
  rw [residual,endpoint,row,row,a]
  ring

theorem Round.advance (p : Round N A b z) (q : Round N B (!b) z)
    (a : MixedStart A b) (d : MixedStart B (!b)) (u : m < N) (f : Bounded A)
    (v : ‖z‖ ≤ 1) (ep : ‖z‖^N ≤ tol) (r : ‖residual N A B m z‖ ≤ 1/10000*2^m) :
    ‖row N A m z‖ < mixedTail b m := by
  have g : ‖poly N (A 0) z‖ ≤ 2 := by simpa using p.full f (Nat.zero_le N)
  have e : ‖poly N (A 0) z * (A m N*z^N)‖ ≤ 2 * tol := by
    rw [norm_mul,norm_mul,norm_pow]
    exact mul_le_mul g ((mul_le_of_le_one_left (by positivity) (f _ _)).trans ep)
      (by positivity) (by norm_num)
  have r' : ‖residual N A B m z - poly N (A 0) z * (A m N*z^N)‖ < 1/1000 * 2^m := by
    refine (norm_sub_le _ _).trans_lt ((add_le_add r e).trans_lt ?_)
    unfold tol
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
  rw [advance_eq a.1 N m B z]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  rw [norm_mul,norm_mul,norm_mul]
  have y := q.head d (by omega : 0+1 ≤ N)
  have t := (mul_le_of_le_one_left (norm_nonneg (poly N (A (m+1)) z)) v).trans
    (p.head a u)
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le r'
    (mul_le_mul y t (by positivity) ((norm_nonneg _).trans y)))
      (mul_le_mul (p 0 (by omega)) (p m u.le) (norm_nonneg _) (mixedTail_nonneg _ _)))
    (mixed_advance b m)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! At the last row the elementary bound by the number of summands is stronger than the bootstrap threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

theorem large_tail (b : Bool) (m : ℕ) (p : 12 ≤ m) : (m:ℝ)+1 < mixedTail b m := by
  induction m, p using Nat.le_induction with
  | base => norm_num [mixedTail]
  | succ m p ih =>
    have eq : mixedTail b (m+1) = 2*mixedTail b m := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      rw [show k+2+1 = k+1+2 by omega,mixedTail,mixedTail,pow_succ]
      ring
    rw [eq,Nat.cast_succ]
    linarith

theorem last (f : Bounded A) (b : Bool) (p : 12 ≤ N) (v : ‖z‖ ≤ 1) :
    ‖row N A N z‖ < mixedTail b N := by
  have l : ‖poly N (A N) z‖ ≤ N := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_) ?_)
    · rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) v)).trans (f _ _)
    simp
  exact (norm_sub_le _ _).trans_lt ((add_le_add l (f _ _)).trans_lt (large_tail _ _ p))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Apply the strict recursion to both orders and both conjugate phases simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def Clean (N : ℕ) (A B : MomentGrid) (b : Bool) (z : ℂ) :=
  ‖z‖ ≤ 1 → ‖z‖^N ≤ tol → Both N A b z → Both N B (!b) z →
  ∀ m < N, ‖residual N A B m z‖ ≤ 1/10000*2^m

theorem improve (p : 12 ≤ N) (f : Bounded A) (a : MixedStart A b) (d : MixedStart B (!b))
    (v : ‖z‖ ≤ 1) (ep : ‖z‖^N ≤ tol) (u : Both N A b z) (w : Both N B (!b) z)
    (r : Clean N A B b z) : StrictRound N A b z := by
  intro m l
  rcases l.eq_or_lt with rfl | l
  · exact last f b p v
  exact u.1.advance w.1 a d l f v ep (r v ep u w m l)

theorem Both.conjugate (v : Both N A b z) : Both N A b (conj z) :=
  ⟨v.2,by rw [starRingEnd_apply,starRingEnd_apply,star_star]; exact v.1⟩

theorem weak_origin (p : 12 ≤ N) (A : MomentGrid) (b : Bool) : Both N A b 0 := by
  rw [Both,map_zero]
  have u : Round N A b 0 := by
    intro m _
    rw [row_zero (by omega),norm_zero]
    exact mixedTail_nonneg _ _
  exact ⟨u,u⟩

theorem travel (p : 12 ≤ N) (f : Bounded A) (g : Bounded B)
    (a : MixedStart A true) (d : MixedStart B false)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : ρ^N ≤ tol) (unit : ‖w‖ = 1)
    (reg : ∀ z, OnRadius w z → ‖z‖ ≤ ρ → Clean N A B true z ∧ Clean N B A false z) :
    Both N A true (ρ*w) := by
  have x := round_fence N A true
  have y := round_fence N B false
  have both := (x.and x.conjugate).and (y.and y.conjugate)
  refine (both.travel e w ⟨weak_origin p A true,weak_origin p B false⟩ ?_).1
  rintro s sp sr ⟨u,v⟩
  have on : OnRadius w (s*w) := ⟨s,sp,sr.trans j,Or.inl rfl⟩
  have eq : ‖(s:ℂ)*w‖ = s := by rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg sp]
  have r := eq.le.trans sr
  have rc : ‖conj ((s:ℂ)*w)‖ ≤ ρ := by rw [Complex.norm_conj]; exact r
  have ep := (pow_le_pow_left₀ (norm_nonneg _) r N).trans k
  have ec := (pow_le_pow_left₀ (norm_nonneg _) rc N).trans k
  obtain ⟨h₁,h₂⟩ := reg _ on r
  obtain ⟨k₁,k₂⟩ := reg _ on.conjugate rc
  exact ⟨⟨improve p f a d (r.trans j) ep u v h₁,
           improve p f a d (rc.trans j) ec (Both.conjugate u) (Both.conjugate v) k₁⟩,
         ⟨improve p g d a (r.trans j) ep v u h₂,
           improve p g d a (rc.trans j) ec (Both.conjugate v) (Both.conjugate u) k₂⟩⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Triangular truncation of a square sum isolates those coefficients tested by a finite design. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem diagonal (f : ℕ → ℕ → ℂ) (p : n < N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i+j=n then f i j else 0) =
      ∑ i ∈ range (n+1), f i (n-i) := by
  rw [← sum_subset (range_mono p : range (n+1) ⊆ range N) (f := fun i =>
    ∑ j ∈ range N, if i+j=n then f i j else 0) ?_]
  · refine sum_congr rfl fun i hi => ?_
    have a := mem_range.mp hi
    rw [sum_eq_single_of_mem (n-i) (mem_range.mpr (by omega : n-i < N))]
    · exact ite_eq_left (by omega)
    intro j _ w
    exact ite_eq_right (by omega)
  intro i _ a
  rw [mem_range] at a
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem triangle (f : ℕ → ℕ → ℂ) (p : n ≤ N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i+j<n then f i j else 0) =
      ∑ k ∈ range n, ∑ i ∈ range (k+1), f i (k-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (i j : ℕ) : (if i+j<n+1 then f i j else 0) =
        (if i+j<n then f i j else 0) + (if i+j=n then f i j else 0) := by
      split_ifs <;> first | omega | simp
    simp_rw [h,sum_add_distrib]
    rw [sum_range_succ _ n,diagonal f p,ih (by omega)]

def grid (N : ℕ) (f : ℕ → ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i j * z^(i+j+1)

theorem grid_low (f : ℕ → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (∑ i ∈ range N, ∑ j ∈ range N, if i+j<N then f i j*z^(i+j+1) else 0) =
      ∑ k ∈ range N, (∑ i ∈ range (k+1), f i (k-i))*z^(k+1) := by
  rw [triangle (fun i j => f i j*z^(i+j+1)) le_rfl]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A product of two one-variable polynomials has an exact square-grid expansion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem grid_pair (N : ℕ) (f g : ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i*g j) z = poly N f z * (z * poly N g z) := by
  unfold grid poly
  rw [mul_sum (range N) _ z,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ,pow_add]
  ring

theorem grid_sub (N : ℕ) (f g : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i j - g i j) z = grid N f z - grid N g z := by
  simp only [grid,sub_mul,sum_sub_distrib]

theorem grid_add (N : ℕ) (f g : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i j + g i j) z = grid N f z + grid N g z := by
  simp only [grid,add_mul,sum_add_distrib]

theorem grid_scale (N : ℕ) (a : ℂ) (f : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => a * f i j) z = a * grid N f z := by
  simp only [grid,mul_assoc,mul_sum]

theorem grid_of_sum {ι : Type} [Fintype ι] (N : ℕ) (f : ι → ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => ∑ k, f k i j) z = ∑ k, grid N (f k) z := by
  simp only [grid,sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grid_residual (N : ℕ) (A B : MomentGrid) (m : ℕ) (z : ℂ) :
    grid N (convolutionTerm A B m) z = residual N A B m z := by
  unfold convolutionTerm residual rowNext
  rw [grid_sub _ (fun i j => A 0 i*A m (j+1)) (fun i j => B 1 i*A (m+1) j),
      grid_pair N (A 0) (fun j => A m (j+1)),grid_pair N (B 1) (A (m+1))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Perturb two factors after summing each radial polynomial. This avoids paying one exceptional rank per moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem pair_bound {a b c d : ℂ}
    (x : ‖a‖ ≤ 8) (y : ‖b‖ ≤ 8*2^m) (v : ‖a-c‖ ≤ tol) (w : ‖b-d‖ ≤ tol*2^m) :
    ‖a*b-c*d‖ ≤ 20*tol*2^m := by
  have h := (norm_sub_le a (a-c)).trans (add_le_add x v)
  rw [sub_sub_cancel] at h
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have p := tol_pos
  refine (add_le_add (mul_le_mul v y (norm_nonneg _) p.le)
    (mul_le_mul h w (norm_nonneg _) (by positivity))).trans ?_
  unfold tol
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

def paired (N : ℕ) (S A X : E →L[ℝ] E) (m : ℕ) (F G : ℕ → E →L[ℝ] E) (z : ℂ) :=
  realPoly N (leftTest S F) z * (z*realPoly N (rightTest S A (X^(m+1)) G) z)

theorem pairing {F G : ℕ → E →L[ℝ] E} (u : ‖z‖ ≤ 1)
    (a : ‖realPoly N (leftTest S F) z‖ ≤ 8)
    (b : ‖z*realPoly N (rightTest S A (X^(m+1)) G) z‖ ≤ 8*2^m)
    (v : fixedTests z N P S F) (w : variedTests z N P S A X G m) :
    ‖paired N S A X m F G z - paired N (P*S) (P*A) X m F G z‖ ≤ 20*tol*2^m := by
  refine pair_bound a b v ?_
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans w

def tested (N : ℕ) (S A X Y : E →L[ℝ] E) (m : ℕ) (z : ℂ) :=
  grid N (fun i j => (loopTerm S (adjoint A*X^(m+1)) X Y i j:ℂ)) z

theorem tested_eq (N : ℕ) (S A X Y : E →L[ℝ] E) (m : ℕ) (z : ℂ) :
    tested N S A X Y m z =
      paired N S A X m (fun i => (Y*X)^i) (altWord X Y) z -
      paired N S A X m (altWord X Y) (fun j => (X*Y)^j) z := by
  unfold tested paired realPoly
  rw [← grid_pair,← grid_pair,← grid_sub]
  simp only [loopTerm,rightTest,leftTest,Complex.ofReal_sub,Complex.ofReal_mul]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The total error from ignoring high coefficients is controlled by a single geometric cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem grid_estimate {f : ℕ → ℕ → ℂ} (b : ∀ i j, ‖f i j‖ ≤ 8)
    (l : ∑ k ∈ range N, ‖∑ i ∈ range (k+1), f i (k-i)‖ ≤ ε)
    (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) : ‖grid N f z‖ ≤ ε+8*tol := by
  let g (i j : ℕ) := if i+j<N then f i j*z^(i+j+1) else 0
  let r (i j : ℕ) := f i j*z^(i+j+1) - g i j
  have l' : ‖∑ i ∈ range N, ∑ j ∈ range N, g i j‖ ≤ ε := by
    unfold g
    rw [grid_low]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans l)
    intro k _
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) u)
  have hi (i j : ℕ) : ‖r i j‖ ≤ 8*‖z‖^N := by
    unfold r g
    split
    · rw [sub_self,norm_zero]; positivity
    rw [sub_zero,norm_mul,norm_pow]
    exact mul_le_mul (b _ _) (pow_le_pow_of_le_one (norm_nonneg z) u (by omega))
      (by positivity) (by norm_num)
  have h : ‖∑ i ∈ range N, ∑ j ∈ range N, r i j‖ ≤ 8*tol := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hi i j)).trans ?_)
    simp only [sum_const,card_range,nsmul_eq_mul]
    linarith only [d]
  have eq : grid N f z =
      (∑ i ∈ range N, ∑ j ∈ range N, g i j)+(∑ i ∈ range N, ∑ j ∈ range N, r i j) := by
    simp only [grid,r,sum_sub_distrib,add_sub_cancel]
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add l' h)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Screened coordinate polynomials on the smaller disc satisfy the loop estimate including their high coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {l w₀ : Fin 4}

def testedRow (N : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E) (m : ℕ) (w₀ : Fin 4) (z : ℂ) :=
  ∑ l, tested N (R l) (R w₀) X Y m z

def entry (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E) (m : ℕ) (w₀ : Fin 4) (i j : ℕ) : ℂ :=
  ∑ l, (loopTerm (R l) (adjoint (R w₀)*X^(m+1)) X Y i j:ℂ)

theorem tested_row (N : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E)
    (m : ℕ) (w₀ : Fin 4) (z : ℂ) :
    testedRow N R X Y m w₀ z = grid N (entry R X Y m w₀) z :=
  (grid_of_sum N (fun l i j => (loopTerm (R l) (adjoint (R w₀)*X^(m+1)) X Y i j:ℂ)) z).symm

theorem tested_small (p : ∀ i, ‖R i‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (m : ℕ) (w₀ : Fin 4) (i j : ℕ) : ‖entry R X Y m w₀ i j‖ ≤ 8 := by
  have b := mul_small ((adjoint.norm_map _).le.trans (p w₀)) (pow_small x (m+1))
  refine (norm_sum_le _ _).trans ?_
  simp_rw [Complex.norm_real,Real.norm_eq_abs]
  refine (sum_le_sum fun l _ => loopTerm_bound (p l) b x y i j).trans ?_
  norm_num

theorem screened_grid (p : ∀ i, ‖R i‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (v : GoodTrace N η R X Z U) (e : η ≤ tol)
    (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) (g : m ≤ N) (w₀ : Fin 4) :
    ‖testedRow N R X (spun Z U) m w₀ z‖ ≤ 9*tol*2^m := by
  have l : ∑ k ∈ range N, ‖∑ i ∈ range (k+1), entry R X (spun Z U) m w₀ i (k-i)‖ ≤ η*2^m := by
    simp only [entry,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact v _ g w₀
  rw [tested_row]
  refine (grid_estimate (tested_small p x y m w₀) l u d).trans ?_
  have q := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^m)
  have a := le_mul_of_one_le_right tol_pos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m))
  linarith only [q,a]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Control a real-linear combination of coefficients at complex arguments using both conjugate phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def dominated (f : ℕ → ℝ) (g : ℕ → ℂ) :=
  ∀ (c : ℕ → ℝ) (N : ℕ), |∑ j ∈ range N, c j * f j| ≤ ‖∑ j ∈ range N, (c j:ℂ) * g j‖

theorem split_parts (N : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    ∑ j ∈ range N, ((z^j).re:ℂ)*f j = (poly N f z+poly N f (conj z))/2 ∧
    Complex.I * (∑ j ∈ range N, ((z^j).im:ℂ)*f j) = (poly N f z-poly N f (conj z))/2 := by
  unfold poly
  rw [← sum_add_distrib,← sum_sub_distrib,sum_div,sum_div,mul_sum]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    rw [← map_pow,eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
    generalize z^i = v; apply Complex.ext <;> simp <;> ring
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow,eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  generalize z^i = v; apply Complex.ext <;> simp <;> ring

theorem dominated.bound {f : ℕ → ℝ} {g : ℕ → ℂ} (h : dominated f g) (N : ℕ) (z : ℂ) :
    ‖realPoly N f z‖ ≤ ‖poly N g z‖ + ‖poly N g (conj z)‖ := by
  have a := h (fun i => (z^i).re) N
  have b := h (fun i => (z^i).im) N
  obtain ⟨x,y⟩ := split_parts N z g
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [realPoly,poly,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  simp_rw [mul_comm (f _)]
  refine (add_le_add a b).trans ?_
  rw [x,← one_mul ‖∑ i ∈ range N, ((z^i).im:ℂ)*g i‖,← Complex.norm_I,← norm_mul,y,
    norm_div,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  change _ ≤ ‖poly N g z‖ + ‖poly N g (conj z)‖
  linarith only [norm_add_le (poly N g z) (poly N g (conj z)),norm_sub_le (poly N g z) (poly N g (conj z))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
