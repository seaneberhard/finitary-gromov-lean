/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndConjugateMoments
public import PowerGap.TightEndDiscComplex
public import PowerGap.TightEndDiscRegular
public import PowerGap.TightEndShieldedRule

/-! The scalar coordinate inequalities apply to each real linear combination of the consecutive words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Unscreened first factors are controlled by the two conjugate phase bounds on rows zero and one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Transfer the row bounds to the second factors, including the shift by one degree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The exception contributes two polynomial perturbations for each scalar and each orientation of the cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! On a regular phase the loop equation for the original traces is accurate enough to close the bootstrap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The inverse sample is used in the second order by conjugating the whole moment grid, without moving the projector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first and second equations applied before the summability induction. The rough bound on the second moment uses only the unitarity bounds on the mixed moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

theorem Meets.single (p : Meets L ε A B) (a : m ≤ L) (u : k < L) :
    ‖loopDefect A B m k‖ ≤ ε*2^m :=
  le_trans (single_le_sum (f := fun n => ‖loopDefect A B m n‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr u)) (p _ a)

theorem Meets.first (p : Meets L ε A B) (a : A 0 0 = 1) (u : 1 ≤ L) :
    ‖A 0 1 - B 1 0 * A 1 0‖ ≤ ε := by
  simpa [loopDefect,convolutionTerm,a] using p.single (Nat.zero_le _) (by omega : 0 < L)

theorem degree_two (a : A 0 0 = 1) (B : MomentGrid) :
    A 0 2 = loopDefect A B 0 1 + B 1 0 * A 1 1 + B 1 1 * A 1 0 - A 0 1 * A 0 1 := by
  simp [loopDefect,sum_range_succ,convolutionTerm,a]
  ring

theorem Meets.second (p : Meets L ε A B) (a : A 0 0 = 1) (u : 2 ≤ L)
    (e : ε ≤ 1/1000) (x : ‖A 1 0‖ ≤ 1/100) (y : ‖B 1 0‖ ≤ 1/100)
    (z : ‖A 0 1‖ ≤ 2/100) (r : ‖A 1 1‖ ≤ 1) (s : ‖B 1 1‖ ≤ 1) :
    ‖A 0 2‖ ≤ 6/100 := by
  have d := p.single (Nat.zero_le _) (by omega : 1 < L)
  rw [pow_zero,mul_one] at d
  rw [degree_two a B]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (d.trans e)
      ((norm_mul_le _ _).trans (mul_le_mul y r (norm_nonneg _) (by norm_num)))))
        ((norm_mul_le _ _).trans (mul_le_mul s x (norm_nonneg _) (by norm_num)))))
          ((norm_mul_le _ _).trans (mul_le_mul z z (norm_nonneg _) (by norm_num)))).trans ?_)
  norm_num

theorem both_start (a : A 0 0 = 1) (x : ‖A 1 0‖ ≤ 2/100) (y : ‖A 2 0‖ ≤ 6/100)
    (h : ∀ m, ‖A m 0‖ ≤ 1) : SmallStart A := by
  refine ⟨a,?_⟩
  rintro (_ | _ | m)
  · exact x
  · exact y
  exact h _

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The two orders for a group commutator. The initial column is the sequence of power traces or its complex conjugate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

def traces (J : E →L[ℝ] E) (V : Rot E) (m : ℕ) := ctau J ((op V)^m)

def bias (J : E →L[ℝ] E) (V : Rot E) := ‖ctau J (op V)‖

def startGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (op V) (spun (adjoint (op V)) U)

def endGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (spun (adjoint (op V)) U) (op V)

theorem traces_first (J : E →L[ℝ] E) (V : Rot E) : traces J V 1 = ctau J (op V) := by
  rw [traces,pow_one]

theorem start_row (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U 0 m = traces J ⁅V,U⁆ m := by
  rw [startGrid,moments_zero,spun,adj_op_inv,adj_op_inv,traces,commutatorElement_def,
    map_mul,map_mul,map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem start_col (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U m 0 = traces J V m := moments_base _ _ _ _

theorem end_col (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    endGrid J V U m 0 = conj (traces J V m) := by
  have h := scalar_skew (scalar_cases s).1
  rw [endGrid,moments_base,← spun_pow,ctau_spin u.eq h,traces,← ctau_adj h,
    adj_op_inv,← map_pow,← map_pow,adj_op_inv,inv_pow]

theorem end_col_norm (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    ‖endGrid J V U m 0‖ = ‖traces J V m‖ := by rw [end_col s u,Complex.norm_conj]

theorem start_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖startGrid J V U m k‖ ≤ 1 :=
  moments_bound s (norm_op V) (spun_small (by rw [adj_op_inv]; exact norm_op _) U) _ _

theorem end_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖endGrid J V U m k‖ ≤ 1 :=
  moments_bound s (spun_small (by rw [adj_op_inv]; exact norm_op _) U) (norm_op V) _ _

variable [Nontrivial E]

theorem start_init (s : ScalarList J K) (V U : Rot E) : startGrid J V U 0 0 = 1 := by
  rw [start_col,traces,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

theorem end_init (s : ScalarList J K) (V U : Rot E) : endGrid J V U 0 0 = 1 := by
  rw [endGrid,moments_base,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! On each good phase the real trace generating function is small. The zeroth moment is omitted. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {A₀ B₀ : MomentGrid}

def coeff (V : Rot E) (j : ℕ) := tau (op (V^(j+1)))
def signal (N : ℕ) (V : Rot E) (z : ℂ) := z*realPoly N (coeff V) z

theorem coeff_le (V : Rot E) (J : E →L[ℝ] E) (j : ℕ) :
    |coeff V j| ≤ ‖traces J V (j+1)‖ := by
  rw [coeff,traces,← map_pow op]
  exact Complex.abs_re_le_norm (ctau J (op (V^(j+1))))

theorem coeff_dom (r : ∀ i, A₀ 0 i = traces J V i) :
    dominated (coeff V) (fun j => A₀ 0 (j+1)) := by
  intro c n
  simp_rw [r,traces,← map_pow op]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp [coeff,Complex.re_sum,ctau]

theorem signal_control (r : ∀ i, A₀ 0 i = traces J V i) (f : Bounded A₀)
    (v : Both N A₀ true z) (d : ‖z‖^N ≤ tol) :
    ‖signal N V z‖ ≤ 1/40 := by
  have aux {u : ℂ} (w : Round N A₀ true u) (p : ‖u‖^N ≤ tol) :
      ‖u‖*‖poly N (fun j => A₀ 0 (j+1)) u‖ ≤ 1/80 := by
    rw [← norm_mul,← rowNext,endpoint]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow]
    refine (add_le_add (w 0 (by omega))
      ((mul_le_of_le_one_left (by positivity) (f 0 N)).trans p)).trans ?_
    norm_num [mixedTail,tol]
  rw [signal,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((coeff_dom r).bound N z) (norm_nonneg _)).trans ?_
  have d' := aux v.2 (by rw [Complex.norm_conj]; exact d)
  rw [Complex.norm_conj] at d'
  rw [mul_add]
  exact (add_le_add (aux v.1 d) d').trans (by norm_num)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The radial bootstrap succeeds simultaneously on all phases outside an exceptional set of known weight. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {A₀ B₀ : MomentGrid}

theorem small_inside (p : 1 ≤ N) (r : ‖z‖ ≤ ρ) (d : (N:ℝ)^2*ρ^N ≤ tol) :
    (N:ℝ)^2*‖z‖^N ≤ tol ∧ ‖z‖^N ≤ tol := by
  have l : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r N)
    (sq_nonneg (N:ℝ))).trans d
  exact ⟨h,(le_mul_of_one_le_left (by positivity) (one_le_pow₀ l)).trans h⟩

theorem good_signal (p : 12 ≤ N) (f : Bounded A₀) (g : Bounded B₀)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : (N:ℝ)^2*ρ^N ≤ tol) (unit : ‖w‖ = 1)
    (reg : ∀ z, OnRadius w z → ordered N A₀ B₀ z) :
    ‖signal N V (ρ*w)‖ ≤ 1/40 := by
  have m : ‖(ρ:ℂ)*w‖ = ρ := by rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
  have u := (small_inside (by omega) m.le k).2
  refine signal_control r f (travel p f g a d e j (m ▸ u) unit ?_) u
  intro z hz s
  have t := (small_inside (by omega) s k).1
  exact ⟨(reg z hz).1 t,(reg z hz).2 t⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Recover a square-sum estimate on a shorter prefix by finite Parseval quadrature. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

omit [FiniteDimensional ℝ E] in
theorem power_eval (N : ℕ) (V : Rot E) (ρ : ℝ) (z : ℂ) :
    signal N V (ρ*z) = z * poly N (fun i => (↑(ρ^(i+1)*coeff V i):ℂ)) z := by
  unfold signal realPoly poly
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,pow_succ]
  ring

omit [FiniteDimensional ℝ E] in
theorem signal_energy (N : ℕ) (V : Rot E) (ρ : ℝ) :
    ∑ k ∈ range N, ‖signal N V (ρ*phase N k)‖^2 =
      (N:ℝ)*∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 := by
  have r := parseval (N := N) le_rfl (fun i => (↑(ρ^(i+1)*coeff V i):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  refine Eq.trans (sum_congr rfl fun k hk => ?_) r
  rw [power_eval,norm_mul,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_mul]

def Light (L : ℕ) (V : Rot E) := ∑ i ∈ range L, coeff V i ^ 2 ≤ 1/100

omit [FiniteDimensional ℝ E] in
theorem signal_light (p : 0 < N) (d : L ≤ N) (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : 1/2 ≤ ρ^L)
    (small : ∑ i ∈ range N, ‖signal N V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400) :
    Light L V := by
  rw [signal_energy] at small
  have a : ∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 ≤ 1/400 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    exact small.trans_eq (by ring)
  have b := (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => sq_nonneg _)).trans a
  have c (i : ℕ) (hi : i ∈ range L) :
      (1/2:ℝ)^2 * coeff V i ^ 2 ≤ (ρ^(i+1)*coeff V i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (k.trans (pow_le_pow_of_le_one e j (mem_range.mp hi))) 2) (sq_nonneg _)
  have h := (sum_le_sum c).trans b
  rw [← mul_sum] at h
  unfold Light
  linarith only [h]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! One commutator squares the bias up to a small complex error. Further conclusions hold if the first one or two traces start small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

def TwoTraces (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  bias J V ≤ 2/100 ∧ ‖traces J V 2‖ ≤ 6/100

def ShortTail (L : ℕ) (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100

theorem ShortTail.light (h : ShortTail L J V) : Disc.Light L V := by
  refine (sum_le_sum ?_).trans (show ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100 from h)
  intro k _
  have g : |Disc.coeff V k| ≤ 1 := (tau_bound _).trans (norm_op _)
  rw [← sq_abs,sq]
  exact (mul_le_of_le_one_left (abs_nonneg _) g).trans (Disc.coeff_le V J k)

structure SquaresBias (L : ℕ) (ε : ℝ) (J : E →L[ℝ] E) (V W : Rot E) : Prop where
  first : ‖ctau J (op W) - ((bias J V)^2:ℝ)‖ ≤ ε
  second : bias J V ≤ 1/100 → TwoTraces J W
  tail : TwoTraces J V → Disc.Light L W

theorem SquaresBias.upper (p : SquaresBias L ε J V W) :
    bias J W ≤ (bias J V)^2 + ε := by
  have a := (norm_sub_norm_le _ _).trans p.first
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  exact (sub_le_iff_le_add'.mp a)

theorem SquaresBias.real (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ tau (op W) := by
  have a := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans p.first)
  rw [Complex.sub_re,Complex.ofReal_re,ctau_re] at a
  linarith

theorem real_le_bias (J : E →L[ℝ] E) (V : Rot E) : tau (op V) ≤ bias J V :=
  (le_abs_self _).trans (Complex.abs_re_le_norm (ctau J (op V)))

theorem SquaresBias.lower (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ bias J W := p.real.trans (real_le_bias _ _)

variable [Nontrivial E]

theorem commutator_first (s : ScalarList J K) (u : Commute J (op U)) (l : 1 ≤ L)
    (p : Meets L ε (startGrid J V U) (endGrid J V U)) :
    ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ ε := by
  have a := p.first (start_init s _ _) l
  rw [start_row,end_col s u,start_col,traces_first,traces_first,mul_comm,
    Complex.mul_conj,← Complex.sq_norm] at a
  exact a

theorem commutator_tail (s : ScalarList J K) (u : Commute J (op U)) (e : ε ≤ 1/1000)
    (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) (v : TwoTraces J V) :
    ShortTail L J ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  simpa only [ShortTail,start_row] using moments_summable p r e a b

theorem commutator_step (s : ScalarList J K) (u : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) :
    SquaresBias L ε J V ⁅V,U⁆ := by
  have h := commutator_first s u (by omega : 1 ≤ L) p
  refine ⟨h,?_,fun v => (commutator_tail s u e p r v).light⟩
  intro v
  have a := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  have b : ‖ctau J (op ⁅V,U⁆)‖ ≤ 2/100 := by
    have n : 0 ≤ bias J V := norm_nonneg _
    nlinarith
  refine ⟨b,?_⟩
  rw [← start_row]
  apply p.second (start_init s _ _) l e _ _ _ (start_bound s _ _ _ _) (end_bound s _ _ _ _)
  · rw [start_col,traces_first]; exact v
  · rw [end_col_norm s u,traces_first]; exact v
  rw [start_row,traces_first]; exact b

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Normalized Hilbert-Schmidt coordinates and the trace description of their inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

def frame (X : E →L[ℝ] E) : E ⊗[ℝ] E := (√(dR E))⁻¹ • vec X

theorem vec_trace (X Y : E →L[ℝ] E) :
    ⟪vec X,vec Y⟫ = realTr (adjoint X*Y) := by
  let b := stdOrthonormalBasis ℝ E
  rw [pair_inner b,mat_vec,mat_vec,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint X (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_comm]

theorem vec_square (X : E →L[ℝ] E) :
    ‖vec X‖^2 = realTr (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,vec_trace]

theorem frame_inner (X Y : E →L[ℝ] E) :
    ⟪frame X,frame Y⟫ = tau (adjoint X*Y) := by
  unfold frame
  erw [real_inner_smul_left (vec X) _ (√(dR E))⁻¹,real_inner_smul_right (vec X) (vec Y),vec_trace,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (dR_nonneg E),tau_eq]

theorem frame_square (X : E →L[ℝ] E) : ‖frame X‖^2 = tau (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,frame_inner]

theorem frame_sub (X Y : E →L[ℝ] E) : frame (X-Y) = frame X - frame Y := by
  rw [frame,frame,frame,vec_sub,smul_sub]

theorem frame_small (X : E →L[ℝ] E) : ‖frame X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frame_square,sq]
  refine (le_abs_self _).trans ((tau_bound _).trans ((norm_mul_le _ _).trans ?_))
  rw [adjoint.norm_map]

theorem frame_pair (U V : Rot E) :
    ⟪frame (op U),frame (op V)⟫ = tau (op (U⁻¹*V)) := by
  rw [frame_inner,adj_op_inv,map_mul op]

variable [Nontrivial E]

theorem frame_unit (U : Rot E) : ‖frame (op U)‖ = 1 := by
  have a : ‖frame (op U)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,frame_pair,inv_mul_cancel,map_one,tau_one]
  nlinarith [norm_nonneg (frame (op U))]

theorem vec_to_frame (X : E →L[ℝ] E) : vec X = √(dR E) • frame X := by
  rw [frame,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos_of_pos dR_pos).ne',one_smul]

theorem frame_large (X : E →L[ℝ] E) : ‖X‖ ≤ √(dR E)*‖frame X‖ := by
  have m := mat_op (vec X)
  rw [mat_vec,vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at m
  exact m

theorem vec_scale (X : E →L[ℝ] E) : ‖vec X‖^2 = dR E*‖frame X‖^2 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg _)]

omit [Nontrivial E] in
theorem frame_left (U : Rot E) (X : E →L[ℝ] E) : ‖frame (op U * X)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,← mul_assoc (adjoint (op U)),
      adj_op_inv,← map_mul op,inv_mul_cancel,map_one,one_mul]

omit [Nontrivial E] in
theorem frame_right (U : Rot E) (X : E →L[ℝ] E) : ‖frame (X * op U)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,tau_comm (adjoint (op U)),
      mul_assoc,mul_assoc,adj_op_inv,← map_mul op,mul_inv_cancel,map_one,mul_one]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! First returns of the normalized identity to its own span. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


def away (V : Rot E) : ℕ → E →L[ℝ] E
  | 0 => 1
  | n+1 => op V*away V n - tau (op V*away V n) • (1 : E →L[ℝ] E)

def visit (V : Rot E) (n : ℕ) := tau (op V*away V n)

variable [Nontrivial E]

theorem away_trace (V : Rot E) (n : ℕ) : tau (away V (n+1)) = 0 := by
  rw [away,map_sub,map_smul,tau_one,smul_eq_mul,mul_one,sub_self]

theorem split_frame (C : E →L[ℝ] E) :
    ‖frame (C - tau C • (1 : E →L[ℝ] E))‖^2 + (tau C)^2 = ‖frame C‖^2 := by
  have a : frame (tau C • (1 : E →L[ℝ] E)) = tau C • frame (1 : E →L[ℝ] E) := by
    rw [frame,vec_smul,smul_comm,← frame]
  rw [frame_sub,a,norm_sub_sq_real]
  erw [real_inner_smul_right (frame C) (frame (1:E →L[ℝ] E)),real_inner_comm,frame_inner,
    adjoint_one,one_mul]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,frame_square (1 : E →L[ℝ] E),adjoint_one,one_mul,tau_one]
  ring

theorem away_square (V : Rot E) (n : ℕ) :
    ‖frame (away V (n+1))‖^2 + (visit V n)^2 = ‖frame (away V n)‖^2 := by
  rw [away,visit,split_frame,frame_left]

theorem away_norm (V : Rot E) (n : ℕ) : ‖frame (away V n)‖ ≤ 1 := by
  induction n with
  | zero =>
    simpa only [away,map_one] using (frame_unit (1 : Rot E)).le
  | succ n ih =>
    have a := pow_le_pow_left₀ (norm_nonneg _) ih 2
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
      ((away_square V n).le.trans a)) zero_le_one

theorem visit_bound (V : Rot E) (n : ℕ) : |visit V n| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((away_square V n).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (away_norm V n) _))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
