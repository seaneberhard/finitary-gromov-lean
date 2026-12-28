/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetPlaneMass
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Operations

/-! Flat interpolation on the two values zero and one by a finite Bernstein sum. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

variable {R : Type*} [CommRing R]

def basis (n : ℕ) (x : R) (r : ℕ) : R :=
  x^r * (1-x)^(n-r) * (n.choose r : R)

def flat (j : ℕ) (x : R) : R := ∑ r ∈ range (j+1), basis (2*j+1) x r

theorem total (n : ℕ) (x : R) : ∑ r ∈ range (n+1), basis n x r = 1 := by
  unfold basis
  rw [← add_pow, add_sub_cancel, one_pow]

theorem rest (j : ℕ) (x : R) :
    flat j x + ∑ r ∈ range (j+1), basis (2*j+1) x (j+1+r) = 1 := by
  unfold flat
  rw [← sum_range_add, show j+1+(j+1) = 2*j+1+1 by omega]
  exact total (2*j+1) x

theorem at_zero {I : Ideal R} {x : R} (h : x ∈ I) (j : ℕ) :
    flat j x - 1 ∈ I^(j+1) := by
  have hr : (∑ r ∈ range (j+1), basis (2*j+1) x (j+1+r)) ∈ I^(j+1) := by
    apply Submodule.sum_mem
    intro r _
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_right
    exact Ideal.pow_le_pow_right (Nat.le_add_right _ _) (Ideal.pow_mem_pow h _)
  rw [← rest j x, sub_add_cancel_left]
  exact (I^(j+1)).neg_mem hr

theorem at_one {I : Ideal R} {x : R} (h : 1-x ∈ I) (j : ℕ) :
    flat j x ∈ I^(j+1) := by
  apply Submodule.sum_mem
  intro r hr
  have rr := mem_range.mp hr
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  exact Ideal.pow_le_pow_right (by omega : j+1 ≤ 2*j+1-r) (Ideal.pow_mem_pow h _)

def piece : ℕ → R → R
 | 0, x => flat 0 x
 | j+1, x => flat (j+1) x - flat j x

theorem piece_mem {I : Ideal R} {x : R} (h : x ∈ I ∨ 1-x ∈ I) (j : ℕ) :
    piece j x ∈ I^j := by
  cases j with
  | zero => simp [Ideal.one_eq_top]
  | succ j =>
    change flat (j+1) x - flat j x ∈ I^(j+1)
    rcases h with h|h
    · rw [← sub_sub_sub_cancel_right (flat (j+1) x) (flat j x) 1]
      exact (I^(j+1)).sub_mem (Ideal.pow_le_pow_right (Nat.le_succ _) (at_zero h _))
        (at_zero h j)
    · exact (I^(j+1)).sub_mem (Ideal.pow_le_pow_right (Nat.le_succ _) (at_one h _))
        (at_one h j)

theorem reconstruct (j : ℕ) (x : R) : (∑ r ∈ range (j+1), piece r x) = flat j x := by
  induction j with
  | zero => simp [piece]
  | succ j ih => rw [sum_range_succ, ih, piece, add_sub_cancel]

end Growth.ScalarGrid.Seam

end

/-! Truncate products by the sum of their orders in an ideal. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

theorem prod_congruent {I : Ideal R} (f g : ι → R) (h : ∀ i, f i - g i ∈ I) :
    (∏ i, f i) - (∏ i, g i) ∈ I := by
  classical
  suffices ∀ S : Finset ι, (∏ i ∈ S, f i) - (∏ i ∈ S, g i) ∈ I from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have id (x y u v : R) : x*u-y*v = (x-y)*u + y*(u-v) := by ring
    rw [id]
    exact I.add_mem (I.mul_mem_right _ (h a)) (I.mul_mem_left _ ih)

def kept (ι : Type*) [Fintype ι] [DecidableEq ι] (J : ℕ) : Finset (ι → Fin (J+1)) :=
  univ.filter (fun f => (∑ i, (f i).val) ≤ J)

theorem prod_piece {J : ℕ} {I : Ideal R} (p : ι → ℕ → R) (h : ∀ i r, p i r ∈ I^r)
    (f : ι → Fin (J+1)) : (∏ i, p i (f i).val) ∈ I^(∑ i, (f i).val) := by
  rw [← prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => h i (f i).val)

theorem truncate [DecidableEq ι] {J : ℕ} {I : Ideal R} (p : ι → ℕ → R)
    (h : ∀ i r, p i r ∈ I^r) :
    (∑ f ∈ kept ι J, ∏ i, p i (f i).val) - (∏ i, ∑ r ∈ range (J+1), p i r) ∈ I^(J+1) := by
  let t : (ι → Fin (J+1)) → R := fun f => ∏ i, p i (f i).val
  let ok : (ι → Fin (J+1)) → Prop := fun f => (∑ i, (f i).val) ≤ J
  have full : (∏ i, ∑ r ∈ range (J+1), p i r) = ∑ f, t f := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.prod_sum (fun (i : ι) (r : Fin (J+1)) => p i r.val)
  have away : (∑ f with ¬ok f, t f) ∈ I^(J+1) := by
    apply Submodule.sum_mem
    intro f hf
    have large := Nat.lt_of_not_ge (mem_filter.mp hf).2
    exact Ideal.pow_le_pow_right large (prod_piece p h f)
  rw [full, ← sum_filter_add_sum_filter_not univ ok t]
  change (∑ f with ok f, t f) - ((∑ f with ok f, t f) + ∑ f with ¬ok f, t f) ∈ I^(J+1)
  rw [sub_add_cancel_left]
  exact (I^(J+1)).neg_mem away

end Growth.ScalarGrid.Seam

end

/-! A constant jet that records the number of vanishing cells. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

def layer (b : ι → R) (a : R) (j : ℕ) : R :=
  (if j = 0 then 1 else 0) - a*(∑ i, piece j (b i))

theorem layer_mem {I : Ideal R} {b : ι → R} (h : ∀ i, b i ∈ I ∨ 1-b i ∈ I)
    (a : R) (j : ℕ) : layer b a j ∈ I^j := by
  unfold layer
  apply Submodule.sub_mem
  · by_cases z : j = 0
    · simp [z, Ideal.one_eq_top]
    · simp [z]
  · exact Ideal.mul_mem_left _ _ (Submodule.sum_mem _ (fun i _ => piece_mem (h i) j))

theorem layer_sum (b : ι → R) (a : R) (J : ℕ) :
    ∑ j ∈ range (J+1), layer b a j = 1 - a*(∑ i, flat J (b i)) := by
  unfold layer
  rw [sum_sub_distrib, ← mul_sum, sum_comm (s := range (J+1)) (t := univ)]
  simp [reconstruct]

variable [DecidableEq ι] {I : Ideal R} {b : ι → R} {E : Finset ι}

structure Pattern (I : Ideal R) (b : ι → R) (E : Finset ι) : Prop where
  on : ∀ i ∈ E, b i ∈ I
  off : ∀ i ∉ E, 1-b i ∈ I

omit [Fintype ι] in
theorem Pattern.cells (h : Pattern I b E) (i : ι) : b i ∈ I ∨ 1-b i ∈ I := by
  by_cases m : i ∈ E
  · exact Or.inl (h.on i m)
  · exact Or.inr (h.off i m)

theorem Pattern.count (h : Pattern I b E) (J : ℕ) :
    (∑ i, flat J (b i)) - E.card ∈ I^(J+1) := by
  have a : (∑ i : ι, if i ∈ E then (1:R) else 0) = E.card := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [← a, ← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  by_cases m : i ∈ E
  · simp only [m, ite_true]
    exact at_zero (h.on i m) J
  · simp only [m, ite_false, sub_zero]
    exact at_one (h.off i m) J

theorem Pattern.linear (h : Pattern I b E) (a : R) (J : ℕ) :
    (∑ j ∈ range (J+1), layer b a j) - (1 - a*E.card) ∈ I^(J+1) := by
  rw [layer_sum, sub_sub_sub_cancel_left, ← mul_sub]
  apply Ideal.mul_mem_left
  simpa only [neg_sub] using (I^(J+1)).neg_mem (h.count J)

end Growth.ScalarGrid.Seam

end

/-! All jets on the common grid, with terms of combined order at most J. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

def selector (b : ι → R) (J : ℕ) (u : ℕ → R) : R :=
  ∑ f ∈ kept (Fin J) J, ∏ a : Fin J, layer b (u (a.val+1)) (f a).val

def Reciprocal (J : ℕ) (u : ℕ → R) : Prop :=
  ∀ a, 1 ≤ a → a ≤ J → u a * ↑a = 1

theorem hamming {H J : ℕ} {u : ℕ → R} (hu : Reciprocal J u) (h : H ≤ J) :
    (∏ a : Fin J, (1 - u (a.val+1) * H)) = if H = 0 then 1 else 0 := by
  by_cases e : H = 0
  · simp [e]
  simp only [e, ite_false]
  let a : Fin J := ⟨H-1, by omega⟩
  have val : a.val+1 = H := Nat.sub_add_cancel (by omega)
  exact prod_eq_zero (mem_univ a) (by rw [val, hu _ (by omega) h, sub_self])

variable [DecidableEq ι] {b : ι → R} {E : Finset ι} {I : Ideal R} {J : ℕ} {u : ℕ → R}

theorem Pattern.jet (h : Pattern I b E) (hu : Reciprocal J u) (size : E.card ≤ J) :
    selector b J u - (if E.card = 0 then 1 else 0) ∈ I^(J+1) := by
  let p (a : Fin J) := layer b (u (a.val+1))
  have one : selector b J u - (∏ a : Fin J, ∑ j ∈ range (J+1), p a j) ∈ I^(J+1) :=
    truncate p (fun a => layer_mem h.cells _)
  have two := prod_congruent (I := I^(J+1)) (fun a : Fin J => ∑ j ∈ range (J+1), p a j)
    (fun a => 1 - u (a.val+1)*E.card) (fun a => h.linear _ _)
  rw [hamming hu size] at two
  simpa only [sub_add_sub_cancel] using (I^(J+1)).add_mem one two

end Growth.ScalarGrid.Seam

end

/-! The coefficient norm on multivariate complex polynomials. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

def mass (P : Poly) : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖

theorem mass_nonneg (P : Poly) : 0 ≤ mass P :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem mass_extend (P : Poly) {S : Finset (σ →₀ ℕ)} (le : P.support ⊆ S) :
    mass P = ∑ m ∈ S, ‖P.coeff m‖ := by
  apply sum_subset le
  intro m _ nm
  rw [mem_support_iff, not_not] at nm
  rw [nm,norm_zero]

theorem mass_monomial (m : σ →₀ ℕ) (a : ℂ) : mass (monomial m a) = ‖a‖ := by
  classical
  rw [mass_extend _ support_monomial_subset, sum_singleton, coeff_monomial]
  simp

theorem mass_C (a : ℂ) : mass (C a : Poly) = ‖a‖ := by
  rw [C_apply, mass_monomial]

theorem mass_zero : mass (0 : Poly) = 0 := by
  simpa only [map_zero, norm_zero] using (mass_C (σ := σ) 0)

theorem mass_one : mass (1 : Poly) = 1 := by
  simpa only [map_one, norm_one] using (mass_C (σ := σ) 1)

theorem mass_X (i : σ) : mass (X i : Poly) = 1 := by
  rw [← pow_one (X i : Poly), X_pow_eq_monomial, mass_monomial, norm_one]

theorem mass_add (P Q : Poly) : mass (P+Q) ≤ mass P + mass Q := by
  classical
  rw [mass_extend _ support_add, mass_extend P subset_union_left, mass_extend Q subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le (P.coeff i) (Q.coeff i)

theorem mass_sum {α : Type*} (S : Finset α) (f : α → Poly) :
    mass (∑ i ∈ S, f i) ≤ ∑ i ∈ S, mass (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (mass_add _ _).trans (add_le_add_right ih _)

theorem mass_mul (P Q : Poly) : mass (P*Q) ≤ mass P * mass Q := by
  calc
    mass (P*Q) = mass (∑ u ∈ P.support, ∑ v ∈ Q.support,
        monomial u (P.coeff u) * monomial v (Q.coeff v)) := by
      simp_rw [← mul_sum, ← as_sum, ← sum_mul, ← as_sum]
    _ ≤ ∑ u ∈ P.support, ∑ v ∈ Q.support,
        mass (monomial u (P.coeff u) * monomial v (Q.coeff v)) :=
      (mass_sum _ _).trans (sum_le_sum fun _ _ => mass_sum _ _)
    _ = mass P * mass Q := by
      simp_rw [monomial_mul_monomial, mass_monomial, norm_mul, ← mul_sum, ← sum_mul]
      rfl

theorem mass_sub (P Q : Poly) : mass (P-Q) ≤ mass P + mass Q := by
  rw [sub_eq_add_neg]
  apply (mass_add _ _).trans
  have n := mass_mul (C (-1) : Poly) Q
  rw [mass_C, norm_neg, norm_one, one_mul, map_neg, map_one, neg_one_mul] at n
  exact add_le_add_right n _

end Growth.ScalarGrid.Seam

end
