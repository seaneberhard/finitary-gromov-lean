/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctConjugateMoments
public import PowerGap.SuccinctFirstMoment

/-! A truncated convolution bound and the finite triangular moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def triangle (p q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), p i * q (k-i)

theorem triangle_succ (p q : ℕ → ℝ) (k : ℕ) :
    triangle p q (k+1) = triangle (fun i => p (i+1)) q k + p 0*q (k+1) := by
  rw [triangle,sum_range_succ',triangle]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem triangle_series (p q : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range (K+1), triangle p q k =
      p 0 * (∑ i ∈ range (K+1), q i) +
      ∑ k ∈ range K, triangle (fun i => p (i+1)) q k := by
  rw [sum_range_succ',sum_range_succ' q]
  simp_rw [triangle_succ]
  rw [sum_add_distrib,← mul_sum]
  have e : triangle p q 0 = p 0 * q 0 := by simp [triangle]
  rw [e]
  ring

theorem triangle_bound (p q : ℕ → ℝ) (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) (K : ℕ) :
    ∑ k ∈ range K, triangle p q k ≤ (∑ i ∈ range K, p i) * ∑ j ∈ range K, q j := by
  induction K generalizing p with
  | zero => simp
  | succ K ih =>
    rw [triangle_series,sum_range_succ' p,add_comm _ (p 0),add_mul]
    refine add_le_add le_rfl ((ih _ (fun _ => a _)).trans
      (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => a _)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) fun _ _ _ => b _

def sizeTail (A : MomentGrid) (m K : ℕ) := ∑ j ∈ range K, ‖A m (j+1)‖

def firstSum (A B : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range (k+1), B 1 i * A (m+1) (k-i)

def tailSum (A : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range k, A 0 (i+1) * A m (k-i)

theorem recursion_eq (h : A 0 0 = 1) (B : MomentGrid) (m k : ℕ) :
    A m (k+1) = loopDefect A B m k + firstSum A B m k - tailSum A m k := by
  rw [loopDefect,firstSum,tailSum]
  simp only [convolutionTerm,sum_sub_distrib,sub_add_cancel]
  rw [sum_range_succ',Nat.sub_zero,h,one_mul,eq_sub_iff_add_eq,add_comm (A m (k+1))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show k-(i+1)+1 = k-i from by have := mem_range.mp hi; omega]

theorem first_sum_bound (A B : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖firstSum A B m k‖ ≤
      (‖B 1 0‖ + sizeTail B 1 K) * (‖A (m+1) 0‖ + sizeTail A (m+1) K) := by
  have h (k : ℕ) :
      ‖firstSum A B m k‖ ≤ triangle (fun i => ‖B 1 i‖) (fun i => ‖A (m+1) i‖) k := by
    unfold firstSum
    exact (norm_sum_le _ _).trans_eq (by simp only [triangle,norm_mul])
  refine (sum_le_sum fun k _ => h k).trans ((triangle_bound _ _
    (fun i => norm_nonneg _) (fun i => norm_nonneg _) _).trans_eq ?_)
  unfold sizeTail
  rw [sum_range_succ',sum_range_succ' (fun i => ‖A (m+1) i‖)]
  ring

theorem tail_sum_bound (A : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖tailSum A m k‖ ≤ sizeTail A 0 K * sizeTail A m K := by
  have h (k : ℕ) :
      ‖tailSum A m (k+1)‖ ≤ triangle (fun i => ‖A 0 (i+1)‖) (fun i => ‖A m (i+1)‖) k := by
    unfold tailSum
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro i e
    dsimp
    rw [norm_mul,show k+1-i=k-i+1 from by have := mem_range.mp e; omega]
  rw [sum_range_succ',show tailSum A m 0 = 0 from by simp [tailSum],norm_zero,add_zero]
  exact (sum_le_sum fun i _ => h i).trans (triangle_bound _ _
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) K)

theorem Meets.triangular (p : Meets L ε A B) (a : A 0 0 = 1) (i : m ≤ L) (r : k+1 ≤ L) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e : ∑ n ∈ range (k+1), ‖loopDefect A B m n‖ ≤ ε*2^m :=
    (sum_le_sum_of_subset_of_nonneg (range_mono r) (fun _ _ _ => norm_nonneg _)).trans (p m i)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Simultaneous induction on the length in the two possible orders. Only the first two nonconstant moments need to start small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def headAllowance : ℕ → ℝ
  | 0 => 2/100
  | 1 => 6/100
  | _+2 => 1

def tailAllowance : ℕ → ℝ
  | 0 => 1/100
  | 1 => 3/100
  | j+2 => 1/10 * 2^j

def SmallStart (A : MomentGrid) := A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ headAllowance m

def Within (A : MomentGrid) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ tailAllowance m

theorem tail_pos (m : ℕ) : 0 ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [tailAllowance]
  | j+2 => rw [tailAllowance]; positivity

theorem advance_allowance (m : ℕ) :
    1/1000 * 2^m + (headAllowance 0 + tailAllowance 1)*(headAllowance m + tailAllowance (m+1))
      + tailAllowance 0 * tailAllowance m ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [headAllowance,tailAllowance]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (headAllowance 0 + tailAllowance 1)*(headAllowance (j+2) + tailAllowance (j+1+2))
      + tailAllowance 0 * tailAllowance (j+2) ≤ _
    norm_num [headAllowance,tailAllowance,pow_succ]
    linarith

theorem tail_nonneg (A : MomentGrid) (m k : ℕ) : 0 ≤ sizeTail A m k :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem Within.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B)
    (x : Within A L k) (y : Within B L k) (r : k+1 ≤ L) : Within A L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (advance_allowance m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (b.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (by norm_num [headAllowance,tailAllowance]))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (tail_pos _)

theorem within_zero (A : MomentGrid) (L : ℕ) : Within A L 0 := by
  intro m _
  simpa [sizeTail] using tail_pos m

theorem simultaneous_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) (l : k ≤ L) : Within A L k ∧ Within B L k := by
  induction k with
  | zero => exact ⟨within_zero _ _,within_zero _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨Within.step p q a b x y l,Within.step r q b a y x l⟩

theorem moments_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (simultaneous_recursion p r q a b le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The second power of the first letter may have arbitrary trace. Use distinct bounds in the two orders of the recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L : ℕ} {ε : ℝ} {b : Bool}

def mixedHead (b : Bool) : ℕ → ℝ
  | 0 => 2/100
  | 1 => if b then 1 else 6/100
  | _+2 => 1

def mixedTail (b : Bool) : ℕ → ℝ
  | 0 => 1/100
  | 1 => if b then 6/100 else 2/100
  | j+2 => 12/100 * 2^j

def MixedStart (A : MomentGrid) (b : Bool) :=
  A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ mixedHead b m

def MixedWithin (A : MomentGrid) (b : Bool) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ mixedTail b m

theorem mixedTail_nonneg (b : Bool) (m : ℕ) : 0 ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | j+2 => rw [mixedTail]; positivity

theorem mixed_advance (b : Bool) (m : ℕ) :
    1/1000 * 2^m + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b m + mixedTail b (m+1))
      + mixedTail b 0 * mixedTail b m ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedHead,mixedTail]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b (j+2) + mixedTail b (j+1+2))
      + mixedTail b 0 * mixedTail b (j+2) ≤ _
    cases b <;> norm_num [mixedHead,mixedTail,pow_succ] <;> linarith

theorem MixedWithin.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem mixed_zero (A : MomentGrid) (b : Bool) (L : ℕ) : MixedWithin A b L 0 := by
  intro m _
  simpa [sizeTail] using mixedTail_nonneg b m

theorem asymmetric_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step p q a d x y l,MixedWithin.step r q d a y x l⟩

theorem asymmetric_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (asymmetric_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Finite Parseval quadrature will be used both for screened trace errors and for the real trace of the product. -/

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

def root (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/N)
def phase (N k : ℕ) := root N ^ k

theorem primitive (p : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N p.ne'

theorem phase_norm (p : 0 < N) (k : ℕ) : ‖phase N k‖ = 1 := by
  rw [phase,norm_pow,(primitive p).norm'_eq_one p.ne',one_pow]

theorem multiply_conj (x : ℂ) : x*conj x = (↑(‖x‖^2:ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_square (u : ‖z‖ = 1) : z*conj z = 1 := by
  rw [multiply_conj,u,one_pow,Complex.ofReal_one]

theorem phase_sum (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, phase N k^i * conj (phase N k^j) = if i=j then (N:ℂ) else 0 := by
  have p : 0 < N := by omega
  by_cases e : i=j
  · subst j
    have same (k : ℕ) : phase N k ^ i * conj (phase N k ^ i) = 1 :=
      unit_square (by rw [norm_pow,phase_norm p,one_pow])
    simp only [same,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  let x := root N ^ i * conj (root N ^ j)
  have unit : x ^ N = 1 := by
    unfold x
    rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm _ j N,
      (primitive p).pow_eq_one,one_pow,one_pow,map_one,mul_one]
  have off : x ≠ 1 := by
    intro he
    have y : root N^i = root N^j := by
      have z := congrArg (fun a => a*root N^j) he
      change root N^i * conj (root N^j) * root N^j = 1*root N^j at z
      rw [mul_assoc,mul_comm (conj _),unit_square (show ‖root N ^ j‖ = 1 from phase_norm p j),mul_one,one_mul] at z
      exact z
    exact e ((primitive p).pow_inj hi hj y)
  rw [ite_eq_right e]
  have r (k : ℕ) : phase N k^i * conj (phase N k^j) = x^k := by
    rw [phase,pow_right_comm,pow_right_comm _ k j]
    simp only [x,mul_pow,map_pow]
  simp_rw [r]
  exact (mul_eq_zero.mp ((geom_sum_mul x N).trans (by rw [unit,sub_self]))).resolve_right
    (sub_ne_zero.mpr off)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Orthogonality on the phases takes squared norm of a polynomial to the energy of its coefficients. -/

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

def poly (n : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range n, f j * z^j

theorem phase_monomial (hi : i < N) (hj : j < N) (a b : ℂ) :
    ∑ k ∈ range N, a*phase N k^i * conj (b*phase N k^j) =
      if i=j then (N:ℂ)*(a*conj b) else 0 := by
  have r (k : ℕ) : a*phase N k^i * conj (b*phase N k^j) =
      a*conj b*(phase N k^i * conj (phase N k^j)) := by rw [map_mul]; ring
  simp_rw [r]
  rw [← mul_sum,phase_sum hi hj]
  split <;> ring

theorem parseval (len : n ≤ N) (f : ℕ → ℂ) :
    ∑ k ∈ range N, ‖poly n f (phase N k)‖^2 = (N:ℝ)*∑ j ∈ range n, ‖f j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← multiply_conj]
  simp only [poly,map_sum,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · simpa only [ite_true] using phase_monomial ((mem_range.mp hi).trans_le len)
      ((mem_range.mp hi).trans_le len) (f i) (f i)
  intro j hj h
  exact (phase_monomial ((mem_range.mp hi).trans_le len) ((mem_range.mp hj).trans_le len)
    (f i) (f j)).trans (ite_eq_right (Ne.symm h))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Any majorant for all prefix sums at a phase is valid on the full radial segment. -/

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

theorem poly_succ (n : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+1) f z = poly n f z + f n*z^n := sum_range_succ _ _

theorem poly_append (n m : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+m) f z = poly n f z + z^n * poly m (fun j => f (n+j)) z := by
  unfold poly
  rw [sum_range_add,mul_sum]
  refine congrArg (_+·) (sum_congr rfl fun i _ => ?_)
  rw [pow_add]
  ring

theorem abel_aux (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) :
    ‖poly n f (s*z) - (s:ℂ)^n*poly n f z‖ ≤ (1-s^n)*ε := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have d : 0 ≤ s^n-s^(n+1) := sub_nonneg.mpr (pow_le_pow_of_le_one a b (by omega))
    rw [show poly (n+1) f (s*z) - (s:ℂ)^(n+1)*poly (n+1) f z =
        (poly n f (s*z) - (s:ℂ)^n*poly n f z) +
          (↑(s^n-s^(n+1):ℝ):ℂ)*poly (n+1) f z by
      rw [poly_succ,poly_succ,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,mul_pow]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d]
    exact (add_le_add (ih fun k hk => u k (by omega))
      (mul_le_mul_of_nonneg_left (u _ le_rfl) d)).trans_eq (by ring)

theorem abel (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) : ‖poly n f (s*z)‖ ≤ ε := by
  refine (norm_le_norm_sub_add _ ((s:ℂ)^n*poly n f z)).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a]
  exact (add_le_add (abel_aux a b u)
    (mul_le_mul_of_nonneg_left (u _ le_rfl) (by positivity))).trans_eq (by ring)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Joining two families of maximal partial sums incurs a controlled quadratic cost. -/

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

def joined (H A B C : ℝ) := ((H+1)/H)*(A+B) + (H+1)*C

theorem joined_left {H A B C : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) :
    A ≤ joined H A B C := by
  have g := (one_le_div p).mpr (show H ≤ H+1 by linarith)
  exact ((le_add_of_nonneg_right b).trans (le_mul_of_one_le_left (add_nonneg a b) g)).trans
    (le_add_of_nonneg_right (by positivity))

theorem joined_right {H A B x y : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : y^2 ≤ B) :
    (x+y)^2 ≤ joined H A B (x^2) := by
  have q : (x+y)^2 ≤ (H+1)/H * (0+y^2) + (H+1)*x^2 := by
    field_simp
    linarith only [sq_nonneg (H*x-y)]
  exact q.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)) _)

theorem joined_sum {H x y : ℝ} {A B C : ℕ → ℝ} (p : 0 < H)
    (a : ∑ k ∈ range N, A k ≤ H^2 * x)
    (b : ∑ k ∈ range N, B k ≤ H^2 * y)
    (c : ∑ k ∈ range N, C k ≤ x) (d : 0 ≤ y) :
    ∑ k ∈ range N, joined H (A k) (B k) (C k) ≤ (H+1)^2 * (x+y) := by
  simp only [joined,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
    (mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_right d)) (by positivity))).trans_eq ?_
  field_simp

def Maximal (N n : ℕ) (f : ℕ → ℂ) (A : ℕ → ℝ) :=
  ∀ k ∈ range N, ∀ i ≤ n, ‖poly i f (phase N k)‖^2 ≤ A k

variable {A B : ℕ → ℝ} {f : ℕ → ℂ}

theorem Maximal.join {H : ℝ} (p : 0 < H) (a : Maximal N n f A)
    (b : Maximal N m (fun j => f (n+j)) B) :
    Maximal N (n+m) f (fun k => joined H (A k) (B k) (‖poly n f (phase N k)‖^2)) := by
  intro k hk i hi
  have ap := (sq_nonneg _).trans (a k hk 0 (Nat.zero_le n))
  by_cases l : i ≤ n
  · exact (a k hk i l).trans (joined_left p ap
      ((sq_nonneg _).trans (b k hk 0 (Nat.zero_le m))) (sq_nonneg _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
  rw [poly_append]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_pow,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_pow,one_mul]
  exact joined_right p ap (b k hk j (by omega))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The Rademacher–Menshov estimate for arbitrary coefficient energies, with an explicit weight for every phase. -/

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

theorem maximal_energy (a : n ≤ N) (l : n ≤ 2^h) {f : ℕ → ℂ} :
    ∃ A : ℕ → ℝ, Maximal N n f A ∧
      ∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*∑ j ∈ range n, ‖f j‖^2) := by
  induction h generalizing f n with
  | zero =>
    refine ⟨fun k => ‖poly n f (phase N k)‖^2,?_,?_⟩
    · intro k _ i hi
      rw [pow_zero] at l
      rcases (show i=0 ∨ i=n by omega) with rfl|rfl
      · simp [poly]
      exact le_rfl
    simpa using (parseval a f).le
  | succ h ih =>
    let u := min n (2^h)
    let v := n-u
    have un : u ≤ n := min_le_left _ _
    have uv : u+v=n := by omega
    have len : v ≤ 2^h := by unfold v u; rw [pow_succ] at l; omega
    obtain ⟨A,r,d⟩ := ih (f := f) (un.trans a) (min_le_right _ _)
    obtain ⟨B,s,e⟩ := ih (f := fun i => f (u+i)) (by omega) len
    have p : 0 < (h:ℝ)+1 := by positivity
    refine ⟨_,uv ▸ (Maximal.join p r s),?_⟩
    refine (joined_sum p d e ((parseval (un.trans a) f).le) (by positivity)).trans_eq ?_
    rw [← uv,sum_range_add,Nat.cast_succ]
    ring

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Maximal cost may be used at a phase and its conjugate for a real coefficient sequence. -/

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

def realPoly (n : ℕ) (f : ℕ → ℝ) (z : ℂ) := poly n (fun j => (f j : ℂ)) z

theorem realPoly_conj (n : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    realPoly n f (conj z) = conj (realPoly n f z) := by
  simp only [realPoly,poly,map_sum,map_mul,map_pow,Complex.conj_ofReal]

def OnRadius (u z : ℂ) := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (z=s*u ∨ z=conj (s*u))

theorem OnRadius.conjugate (v : OnRadius z w) : OnRadius z (conj w) := by
  obtain ⟨s,a,b,rfl|rfl⟩ := v
  · exact ⟨s,a,b,Or.inr rfl⟩
  rw [starRingEnd_apply,starRingEnd_apply,star_star]
  exact ⟨s,a,b,Or.inl rfl⟩

theorem radial_energy (a : n ≤ N) (l : n ≤ 2^h) (f : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*∑ i ∈ range n, (f i)^2)) ∧
      ∀ k ∈ range N, 0 ≤ A k ∧ ∀ z, OnRadius (phase N k) z → ‖realPoly n f z‖^2 ≤ A k := by
  obtain ⟨A,c,a⟩ := maximal_energy a l (f := fun i => (f i:ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at a
  refine ⟨A,a,fun k hk => ?_⟩
  have p := (sq_nonneg _).trans (c k hk 0 (Nat.zero_le n))
  refine ⟨p,fun z w => ?_⟩
  obtain ⟨s,x,y,hz⟩ := w
  have u := abel x y (n := n) (ε := √(A k)) (z := phase N k)
    (f := fun i => (f i:ℂ)) (fun i hi => Real.le_sqrt_of_sq_le (c k hk i hi))
  have d : ‖realPoly n f (s*phase N k)‖^2 ≤ A k :=
    (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (Real.sq_sqrt p)
  rcases hz with rfl|rfl
  · exact d
  rw [realPoly_conj,Complex.norm_conj]
  exact d
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Additive upper bounds on the total weight of exceptional phases permit simultaneous estimates on an entire radius. -/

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

def Charge (N : ℕ) (c : ℝ) (P : ℂ → Prop) :=
  ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ c) ∧
    ∀ k ∈ range N, 0 ≤ A k ∧ (A k ≤ 1 → ∀ z, OnRadius (phase N k) z → P z)

variable {P Q : ℂ → Prop} {c a : ℝ}

theorem Charge.mono (p : Charge N c P) (h : c ≤ a) (v : ∀ z, P z → Q z) : Charge N a Q := by
  obtain ⟨A,b,u⟩ := p
  exact ⟨A,b.trans h,fun k hk => ⟨(u k hk).1,fun w z r => v z ((u k hk).2 w z r)⟩⟩

theorem Charge.and (p : Charge N c P) (q : Charge N a Q) :
    Charge N (c+a) (fun z => P z ∧ Q z) := by
  obtain ⟨A,b,u⟩ := p
  obtain ⟨B,d,v⟩ := q
  refine ⟨fun k => A k+B k,by rw [sum_add_distrib];exact add_le_add b d,fun k hk => ?_⟩
  obtain ⟨x,r⟩ := u k hk
  obtain ⟨y,s⟩ := v k hk
  exact ⟨add_nonneg x y,fun w z h =>
    ⟨r ((le_add_of_nonneg_right y).trans w) z h,s ((le_add_of_nonneg_left x).trans w) z h⟩⟩

theorem sum_charge {ι : Type} (s : Finset ι) {f : ι → ℝ} {R : ι → ℂ → Prop}
    (p : ∀ i, Charge N (f i) (R i)) :
    Charge N (∑ i ∈ s, f i) (fun z => ∀ i ∈ s, R i z) := by
  unfold Charge at p
  choose A b u using p
  refine ⟨fun k => ∑ i ∈ s, A i k,?_,?_⟩
  · rw [sum_comm]
    exact sum_le_sum fun i _ => b i
  intro k hk
  have pos (i : ι) (_ : i ∈ s) := (u i k hk).1
  refine ⟨sum_nonneg pos,fun w z hz i hi => ?_⟩
  exact (u i k hk).2 ((single_le_sum pos hi).trans w) z hz

theorem four_charge {R : Fin 4 → ℂ → Prop} (p : ∀ i, Charge N c (R i)) :
    Charge N (4*c) (fun z => ∀ i, R i z) := by
  simpa using sum_charge univ (f := fun _ => c) p

theorem row_charge {R : ℕ → ℂ → Prop} (u : 0 ≤ c)
    (p : ∀ i, Charge N (c*(1/2)^i) (R i)) (d : ℕ) :
    Charge N (2*c) (fun z => ∀ i ≤ d, R i z) := by
  refine (sum_charge (range (d+1)) p).mono ?_ (fun z v i hi => v i (mem_range.mpr (by omega)))
  rw [← mul_sum,mul_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ u
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ) - 1 < 0)]
  linarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (d+1)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The basic tolerance and the difference of two Fourier sums. -/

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

def tol : ℝ := 1/100000000

theorem tol_pos : 0 < tol := by norm_num [tol]

theorem realPoly_sub (N : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    realPoly N (fun i => f i-g i) z = realPoly N f z - realPoly N g z := by
  simp only [realPoly,poly,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Control each coordinate of a product of traced matrices before perturbing its scalar factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem unit_entry (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (adjoint (units4 J K j)*M)| ≤ ‖ctau J M‖ := by
  obtain ⟨h,w⟩ := missing_terms s c.eq
  fin_cases j
  · change |tau (adjoint 1*M)| ≤ _
    rw [adj_id,one_mul]
    exact Complex.abs_re_le_norm (ctau J M)
  · exact Complex.abs_im_le_norm (ctau J M)
  · change |tau (adjoint K*M)| ≤ _
    rw [h,abs_zero]
    exact norm_nonneg _
  change |tau (adjoint (J*K)*M)| ≤ _
  rw [w,abs_zero]
  exact norm_nonneg _

theorem unit_raw (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (units4 J K j*M)| ≤ ‖ctau J M‖ := by
  have a := unit_entry s c j
  by_cases h : j = 0
  · subst j
    simpa only [units4,Matrix.cons_val_zero,adj_id] using a
  rwa [unit_skew s j h,neg_mul,map_neg,abs_neg] at a

theorem unit_action (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1)
    (M : E →L[ℝ] E) :
    ‖ctau J (adjoint (units4 J K i)*M)‖ ≤ ‖ctau J M‖ := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change ‖ctau J (adjoint J*M)‖ ≤ _
  rw [scalar_skew (scalar_cases s).1,neg_mul]
  rcases (scalar_cases s).1 with hj|hj
  · simp [hj,ctau_zero]
  have neg : ctau J (-(J*M)) = -ctau J (J*M) := by
    apply Complex.ext <;> simp [ctau]
  rw [neg,norm_neg,ctau_imaginary hj,norm_mul,Complex.norm_I,one_mul]

theorem comm_unit (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1) :
    Commute J (adjoint (units4 J K i)) := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change Commute J (adjoint J)
  rw [scalar_skew (scalar_cases s).1]
  exact (Commute.refl _).neg_right

theorem mixed_entry (s : ScalarList J K) (c : Commute J B) (e : Commute J D)
    {i : Fin 4} (lo : i = 0 ∨ i = 1) (j : Fin 4) :
    |tau (adjoint (units4 J K i)*B*units4 J K j*D)| ≤ ‖ctau J (B*D)‖ := by
  let T := adjoint (units4 J K i)*B
  have b : Commute J T := (comm_unit s lo).mul_right c
  have h := unit_raw s (e.mul_right b) j
  rw [← ctau_cycle b.eq (scalar_skew (scalar_cases s).1)] at h
  change |tau (T*units4 J K j*D)| ≤ _
  rw [mul_assoc T (units4 J K j),tau_comm T, mul_assoc (units4 J K j)]
  unfold T at h
  rw [mul_assoc (adjoint _) B D] at h
  exact h.trans (unit_action s lo _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Keep the projection inside both traces when taking the weighted derivative. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def screen (P : E →L[ℝ] E) (R : Fin 4 → E →L[ℝ] E) := fun j => P*R j

omit [FiniteDimensional ℝ E] in
theorem screen_bound (p : ‖P‖ ≤ 1) (r : ∀ i, ‖R i‖ ≤ 1) (i : Fin 4) :
    ‖screen P R i‖ ≤ 1 := mul_small p (r i)

theorem screened_diff [Nontrivial E] (p : ‖P‖ ≤ 1) (r : ∀ i, ‖R i‖ ≤ 1)
    (y : ‖B‖ ≤ 1) (m : ‖X‖ ≤ 1) (d : ‖Y‖ ≤ 1) (k : ℕ) :
    |fullDiff b R P B X Y k - loopSum (screen P R) B X Y k| ≤
      (k+1:ℝ)*(8*(2*(4*0*(dR E)⁻¹)+(dR E)⁻¹)) := by
  have h : Shield ⊥ (screen P R) 1 (4*0*(dR E)⁻¹) := by
    refine ⟨?_,?_,?_⟩
    · exact (norm_one (α := E →L[ℝ] E)).le
    · intro x hx i
      change x = 0 at hx
      simp [hx]
    · intro D _
      simp
  simpa only [fullDiff,localDiff,tiltGen,screen,one_mul] using
    fullDiff_bound b (screen_bound p r) h y m d k

variable [Nontrivial E] {c : ℝ}

theorem shielded_rule (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1)
    (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) (i j : I) :
    ∃ g : Rot E → ℝ, (∀ U, |g U| ≤ (k+1:ℝ)*(k+2)*16*(dR E)⁻¹ *
        |tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k)|) ∧
      |law.mean (fun U => g U + loopSum (screen P (units4 J K)) B X (spun Z U) k *
        localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ (tower t 480770)⁻¹ := by
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have r := cross_thin (b.orthonormal.1 i) (b.orthonormal.1 j)
  have h := p.tangent s (cross_skew _ _) c
  obtain ⟨v,u,w⟩ := h.loop_weight (k := k) big dim x z y (screen_bound p.bound (units4_bound s))
    (inv_nonneg.mpr (dR_nonneg E)) (tiltGen_thin (units4_bound s) p.bound r) (by omega)
  refine ⟨fun U => v U * tau (B*crossGen (b i) (b j)*altWord X (spun Z U) k),?_,?_⟩
  · intro U
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (w U) (abs_nonneg _)
  exact (u.mul (h.trace big dim x z (mul_small y c) k) big).mean big a
    (h.admissible _) (by omega)

theorem shielded_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c^2 ≤ dR E) :
    |law.mean (fun U => loopSum (screen P (units4 J K)) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 480770)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  choose g h e using shielded_rule b big dim a s p x z y small
  refine collect_double b law _ g e ?_
  intro U
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j U).trans ?_
  simp only [← mul_sum]
  have dp := dR_pos (E := E)
  exact mul_le_mul_of_nonneg_left (skew_mass b cp fit y (alt_small x (spun_small z U) k))
    (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
