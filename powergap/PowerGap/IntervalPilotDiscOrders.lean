/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscAdvance
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotDiscSlopes
public import PowerGap.PilotPrelude

/-! At the last row the elementary bound by the number of summands is stronger than the bootstrap threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Apply the strict recursion to both orders and both conjugate phases simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Triangular truncation of a square sum isolates those coefficients tested by a finite design. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A product of two one-variable polynomials has an exact square-grid expansion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Perturb two factors after summing each radial polynomial. This avoids paying one exceptional rank per moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The total error from ignoring high coefficients is controlled by a single geometric cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Screened coordinate polynomials on the smaller disc satisfy the loop estimate including their high coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control a real-linear combination of coefficients at complex arguments using both conjugate phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The scalar coordinate inequalities apply to each real linear combination of the consecutive words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable {F : ℕ → E →L[ℝ] E}

theorem ctau_row (J : E →L[ℝ] E) (F : ℕ → E →L[ℝ] E) (c : ℕ → ℝ) (N : ℕ) :
    ctau J (∑ i ∈ range N, c i • F i) = ∑ i ∈ range N, (c i:ℂ) * ctau J (F i) := by
  apply Complex.ext <;> simp [ctau,mul_sum,Complex.re_sum,Complex.im_sum]

omit [FiniteDimensional ℝ E] in
theorem commute_row (v : ∀ i, Commute J (F i)) (c : ℕ → ℝ) (N : ℕ) :
    Commute J (∑ i ∈ range N, c i • F i) := by
  show _ * _ = _ * _
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,(v i).eq]

theorem left_dominate (s : ScalarList J K) (v : ∀ i, Commute J (F i)) (l : Fin 4) :
    dominated (leftTest (units4 J K l) F) (fun i => ctau J (F i)) := by
  intro c n
  have a := unit_entry s (commute_row v c n) l
  rw [ctau_row] at a
  simpa only [leftTest,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] using a

theorem right_dominate (s : ScalarList J K) (b : Commute J B) (v : ∀ i, Commute J (F i))
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (l : Fin 4) :
    dominated (rightTest (units4 J K l) (units4 J K w) B F) (fun i => ctau J (B*F i)) := by
  intro c n
  have a := mixed_entry s b (commute_row v c n) lo l
  simpa only [rightTest,mul_sum,mul_smul_comm,ctau_row,map_sum,map_smul,smul_eq_mul] using a

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Unscreened first factors are controlled by the two conjugate phase bounds on rows zero and one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem outer_bound {f : ℕ → ℝ} {A : MomentGrid} (q : Both N A b z)
    (r : Bounded A) (d : m ≤ N) (a : dominated f (A m)) :
    ‖realPoly N f z‖ ≤ 4*2^m := by
  refine (a.bound N z).trans ?_
  linarith only [q.1.full r d,q.2.full r d]

theorem left_bounds (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : 1 ≤ N)
    (q : Both N (momentsOf J X Y) b z) (r : Both N (momentsOf J Y X) (!b) z) (l : Fin 4) :
    ‖realPoly N (leftTest (units4 J K l) (fun i => (Y*X)^i)) z‖ ≤ 8 ∧
    ‖realPoly N (leftTest (units4 J K l) (altWord X Y)) z‖ ≤ 8 := by
  have a : ∀ i, Commute J ((Y*X)^i) := (cy.mul_right cx).pow_right
  have d : ∀ i, Commute J (altWord X Y i) :=
    fun i => cy.mul_right ((cx.mul_right cy).pow_right i)
  have h := left_dominate s a l
  have k := left_dominate s d l
  have e : (fun i => ctau J ((Y*X)^i)) = momentsOf J X Y 0 := by
    funext i
    rw [momentsOf,pow_zero,one_mul,ctau_swap s cx]
  have g : (fun i => ctau J (altWord X Y i)) = momentsOf J Y X 1 := by
    funext i
    rw [momentsOf,pow_one,ctau_alt s cy]
  rw [e] at h
  rw [g] at k
  constructor
  · exact (outer_bound q (moments_bound s x y) (Nat.zero_le _) h).trans (by norm_num)
  exact (outer_bound r (moments_bound s y x) p k).trans (by norm_num)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Transfer the row bounds to the second factors, including the shift by one degree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem next_bound {f : ℕ → ℝ} {A : MomentGrid} (q : Both N A b z)
    (r : Bounded A) (d : m ≤ N) (u : ‖z‖ ≤ 1) (a : dominated f (fun j => A m (j+1))) :
    ‖z*realPoly N f z‖ ≤ 4*2^m := by
  have x := q.1.next r d u
  have y := q.2.next r d (by rw [Complex.norm_conj]; exact u)
  unfold rowNext at x y
  rw [norm_mul] at x
  rw [norm_mul,Complex.norm_conj] at y
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (a.bound N z) (norm_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [x,y]

theorem right_bounds (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : m < N) (u : ‖z‖ ≤ 1)
    (q : Both N (momentsOf J X Y) b z) (lo : w₀ = 0 ∨ w₀ = 1) (l : Fin 4) :
    ‖z*realPoly N (rightTest (units4 J K l) (units4 J K w₀) (X^(m+1)) (altWord X Y)) z‖ ≤ 8*2^m ∧
    ‖z*realPoly N (rightTest (units4 J K l) (units4 J K w₀) (X^(m+1)) (fun j => (X*Y)^j)) z‖ ≤ 8*2^m := by
  have d : ∀ i, Commute J (altWord X Y i) :=
    fun i => cy.mul_right ((cx.mul_right cy).pow_right i)
  have h := right_dominate s (cx.pow_right (m+1)) d lo l
  have k := right_dominate s (cx.pow_right (m+1)) ((cx.mul_right cy).pow_right) lo l
  have e : (fun i => ctau J (X^(m+1)*altWord X Y i)) =
      (fun i => momentsOf J X Y m (i+1)) := by
    funext i
    rw [momentsOf,pow_succ X,mul_assoc,alt_power]
  rw [e] at h
  have f : Bounded (momentsOf J X Y) := moments_bound s x y
  constructor
  · exact (next_bound q f p.le u h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans
    ((outer_bound q f p k).trans_eq (by rw [pow_succ]; ring))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The exception contributes two polynomial perturbations for each scalar and each orientation of the cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem regular_difference (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : m < N) (u : ‖z‖ ≤ 1)
    (q : Both N (momentsOf J X Y) b z) (r : Both N (momentsOf J Y X) (!b) z)
    (v : regular N P J K X Y z) (lo : w₀ = 0 ∨ w₀ = 1) :
    ‖testedRow N (units4 J K) X Y m w₀ z -
       testedRow N (screen P (units4 J K)) X Y m w₀ z‖ ≤ 160*tol*2^m := by
  rw [testedRow,testedRow,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin 4, 40*tol*2^m) (sum_le_sum ?_) ?_
  · intro l _
    obtain ⟨a,c⟩ := left_bounds s x y cx cy (by omega) q r l
    obtain ⟨d,e⟩ := right_bounds s x y cx cy p u q lo l
    obtain ⟨⟨f,g⟩,h⟩ := v l
    obtain ⟨i,j⟩ := h w₀
    rw [tested_eq,tested_eq,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (pairing u a d f (i m p.le))
      (pairing u c e g (j m p.le))).trans_eq (by ring))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem entry_complex (s : ScalarList J K) (cx : Commute J X) (cy : Commute J Y)
    (m i j : ℕ) :
    convolutionTerm (momentsOf J X Y) (momentsOf J Y X) m i j =
      entry (units4 J K) X Y m 0 i j + Complex.I * entry (units4 J K) X Y m 1 i j := by
  rw [← loop_coordinate s cx cy]
  simp only [entry,← Complex.ofReal_sum,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  apply Complex.ext <;> simp

theorem residual_complex (s : ScalarList J K) (cx : Commute J X) (cy : Commute J Y)
    (N m : ℕ) (z : ℂ) :
    residual N (momentsOf J X Y) (momentsOf J Y X) m z =
      testedRow N (units4 J K) X Y m 0 z + Complex.I * testedRow N (units4 J K) X Y m 1 z := by
  rw [← grid_residual,tested_row,tested_row,← grid_scale,← grid_add]
  exact congrArg (fun f => grid N f z) (funext fun i => funext fun j => entry_complex s cx cy m i j)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On a regular phase the loop equation for the original traces is accurate enough to close the bootstrap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def cleans (N : ℕ) (A B : MomentGrid) (b : Bool) (z : ℂ) :=
  (N:ℝ)^2*‖z‖^N ≤ tol → Clean N A B b z

theorem regular_clean (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J (spun Z U)) (p : ‖P‖ ≤ 1)
    (v : GoodTrace N η (screen P (units4 J K)) X Z U) (e : η ≤ tol)
    (g : regular N P J K X (spun Z U) z) :
    cleans N (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) b z := by
  intro d u _ a r m k
  have f : ∀ i, ‖screen P (units4 J K) i‖ ≤ 1 := fun i => mul_small p (units4_bound s i)
  have t (w : Fin 4) (l : w = 0 ∨ w = 1) :
      ‖testedRow N (units4 J K) X (spun Z U) m w z‖ ≤ 169*tol*2^m := by
    refine (norm_le_norm_sub_add _ (testedRow N (screen P (units4 J K)) X (spun Z U) m w z)).trans ?_
    exact (add_le_add (regular_difference s x y cx cy k u a r g l)
      (screened_grid f x y v e u d k.le w)).trans_eq (by ring)
  rw [residual_complex s cx cy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (add_le_add (t 0 (Or.inl rfl)) (t 1 (Or.inr rfl))).trans ?_
  unfold tol
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

theorem clean_cost (l : N ≤ 2^h) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J (spun Z U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U) (e : η ≤ tol) (b : Bool) :
    Charge N (72*arcDebit h N ε) (cleans N (momentsOf J X (spun Z U))
      (momentsOf J (spun Z U) X) b) :=
  (regular_arc l p t ep s x y).mono le_rfl (fun _ => regular_clean s x y cx cy p v e)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The inverse sample is used in the second order by conjugating the whole moment grid, without moving the projector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def ordered (N : ℕ) (A B : MomentGrid) (z : ℂ) :=
  cleans N A B true z ∧ cleans N B A false z

theorem orders_cost (l : N ≤ 2^h) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Z‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Z) (c : Commute J (op U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U)
    (w : GoodTrace N η (screen P (units4 J K)) Z X U⁻¹) (e : η ≤ tol) :
    Charge N (144*arcDebit h N ε) (ordered N (momentsOf J X (spun Z U))
      (momentsOf J (spun Z U) X)) := by
  have j := scalar_skew (scalar_cases s).1
  have d := commute_adj c j
  rw [adj_op_inv] at d
  have a := clean_cost l p t ep s x (spun_small y U) cx (commute_spun c j cy) v e true
  have b := clean_cost l p t ep s y (spun_small x U⁻¹) cy (commute_spun d j cx) w e false
  rw [← moments_spin s c Z (spun X U⁻¹),← moments_spin s c (spun X U⁻¹) Z,spun_cancel] at b
  exact (a.and b).mono (le_of_eq (by ring)) (fun _ f => f)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
