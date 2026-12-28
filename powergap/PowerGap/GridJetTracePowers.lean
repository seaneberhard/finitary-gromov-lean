/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTraceSelect

/-! The sum of absolute exponents after identifying the reciprocal variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open Growth.ScalarGrid.Sublist (Pair twin)
open MvPolynomial
variable {k : ℕ}

abbrev Exponent (k : ℕ) := Fin k → ℤ
abbrev LP (k : ℕ) := AddMonoidAlgebra ℂ (Exponent k)

def length (v : Exponent k) : ℕ := ∑ i, (v i).natAbs

def step : Pair k → Exponent k :=
  Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i (-1))

def powers (d : Pair k →₀ ℕ) : Exponent k := d.sum fun i a => a • step i

theorem length_add (u v : Exponent k) : length (u+v) ≤ length u + length v := by
  unfold length
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le (u i) (v i)

theorem length_sum {α : Type} (s : Finset α) (f : α → Exponent k) :
    length (∑ j ∈ s, f j) ≤ ∑ j ∈ s, length (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [length]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (length_add _ _).trans (Nat.add_le_add_left ih _)

theorem length_single (i : Fin k) (b : ℤ) :
    length (Pi.single i b : Exponent k) = b.natAbs := by
  rw [length,sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,Int.natAbs_zero]
  · intro no
    exact (no (mem_univ _)).elim

theorem length_step (i : Pair k) : length (step i) = 1 := by
  cases i with
  | inl j => exact length_single j 1
  | inr j => exact length_single j (-1)

theorem length_nsmul (n : ℕ) (v : Exponent k) : length (n • v) = n * length v := by
  unfold length
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (n • v i).natAbs = n * (v i).natAbs
  rw [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]

theorem length_powers (d : Pair k →₀ ℕ) : length (powers d) ≤ wt d := by
  apply (length_sum d.support (fun i => d i • step i)).trans
  apply sum_le_sum
  intro i _
  rw [length_nsmul,length_step,mul_one]

end Growth.ScalarGrid.Laurent

end

/-! The coefficient norm of a Laurent polynomial. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open Growth.ScalarGrid.Sublist (Pair twin)
open MvPolynomial
variable {k : ℕ}

def weight (P : LP k) : ℝ := ∑ v ∈ P.coeff.support, ‖P.coeff v‖

theorem weight_extend (P : LP k) {S : Finset (Exponent k)} (le : P.coeff.support ⊆ S) :
    weight P = ∑ v ∈ S, ‖P.coeff v‖ := by
  apply sum_subset le
  intro v _ no
  rw [Finsupp.mem_support_iff,not_not] at no
  rw [no,norm_zero]

theorem weight_single (m : Exponent k) (a : ℂ) : weight (AddMonoidAlgebra.single m a) = ‖a‖ :=
  Finsupp.sum_single_index (a := m) (b := a) (h := fun _ b => ‖b‖) norm_zero

theorem weight_zero : weight (0 : LP k) = 0 := by simp [weight]

theorem weight_add (P Q : LP k) : weight (P+Q) ≤ weight P + weight Q := by
  classical
  have h : (P+Q).coeff.support ⊆ P.coeff.support ∪ Q.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.support_add
  rw [weight_extend _ h, weight_extend P subset_union_left, weight_extend Q subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le (P.coeff i) (Q.coeff i)

theorem weight_sum {α : Type} (S : Finset α) (f : α → LP k) :
    weight (∑ i ∈ S, f i) ≤ ∑ i ∈ S, weight (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight_zero]
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (weight_add _ _).trans (add_le_add_right ih _)

end Growth.ScalarGrid.Laurent

end

/-! Reciprocal substitution cannot increase the degree or coefficient norm. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open Growth.ScalarGrid.Sublist (Pair twin)
open MvPolynomial
variable {k : ℕ}

def fold : MvPolynomial (Pair k) ℂ →+* LP k :=
  eval₂Hom AddMonoidAlgebra.singleZeroRingHom (fun i => AddMonoidAlgebra.single (step i) 1)

theorem fold_monomial (d : Pair k →₀ ℕ) (a : ℂ) :
    fold (monomial d a) = AddMonoidAlgebra.single (powers d) a := by
  rw [fold,eval₂Hom_monomial]
  change AddMonoidAlgebra.single 0 a *
    (∏ i ∈ d.support, (AddMonoidAlgebra.single (step i) (1:ℂ)) ^ d i) = _
  simp_rw [AddMonoidAlgebra.single_pow]
  rw [AddMonoidAlgebra.prod_single,AddMonoidAlgebra.single_mul_single]
  simp only [one_pow,prod_const_one,zero_add,mul_one]
  rfl

theorem fold_eq (P : MvPolynomial (Pair k) ℂ) :
    fold P = ∑ d ∈ P.support, AddMonoidAlgebra.single (powers d) (P.coeff d) := by
  conv_lhs => rw [P.as_sum,map_sum]
  simp_rw [fold_monomial]

theorem fold_cost (P : MvPolynomial (Pair k) ℂ) : weight (fold P) ≤ mass P := by
  rw [fold_eq]
  apply (weight_sum _ _).trans
  simp only [weight_single,mass,le_refl]

def degree (Q : LP k) := Q.coeff.support.sup length

theorem fold_degree (P : MvPolynomial (Pair k) ℂ) : degree (fold P) ≤ P.totalDegree := by
  classical
  apply Finset.sup_le
  intro v hv
  by_contra no
  have nz := Finsupp.mem_support_iff.mp hv
  apply nz
  rw [fold_eq,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro d hd
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  have ne : powers d ≠ v := fun e => no (e ▸ (length_powers d).trans (le_totalDegree hd))
  rw [ite_eq_right ne]

end Growth.ScalarGrid.Laurent

end

/-! Evaluation at a point of the algebraic torus commutes with reciprocal substitution. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open Growth.ScalarGrid.Sublist (Pair twin)
open MvPolynomial
variable {k : ℕ}

variable {x : Fin k → ℂ}

def character (h : ∀ i, x i ≠ 0) : Multiplicative (Exponent k) →* ℂ where
  toFun a := ∏ i, x i ^ a.toAdd i
  map_one' := by simp
  map_mul' := by
    intro a b
    change (∏ i, x i ^ (a.toAdd i + b.toAdd i)) =
      (∏ i, x i ^ a.toAdd i) * (∏ i, x i ^ b.toAdd i)
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => zpow_add₀ (h i) _ _

def value (h : ∀ i, x i ≠ 0) : LP k →+* ℂ :=
  (AddMonoidAlgebra.lift ℂ ℂ (Exponent k) (character h)).toRingHom

theorem value_single (h : ∀ i, x i ≠ 0) (v : Exponent k) (b : ℂ) :
    value h (AddMonoidAlgebra.single v b) = b * ∏ i, x i ^ v i := by
  exact AddMonoidAlgebra.lift_single (character h) v b

theorem character_single (x : Fin k → ℂ) (i : Fin k) (b : ℤ) :
    (∏ j, x j ^ (Pi.single i b : Exponent k) j) = x i ^ b := by
  rw [prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zpow_zero]
  · intro no
    exact (no (mem_univ _)).elim

theorem value_variable (h : ∀ i, x i ≠ 0) (a : Pair k) :
    value h (AddMonoidAlgebra.single (step a) 1) = twin x a := by
  rw [value_single,one_mul]
  cases a with
  | inl i => exact (character_single x i 1).trans (zpow_one _)
  | inr i => exact (character_single x i (-1)).trans (zpow_neg_one _)

theorem value_fold (h : ∀ i, x i ≠ 0) (P : MvPolynomial (Pair k) ℂ) :
    value h (fold P) = eval (twin x) P := by
  have e : (value h).comp fold = eval (twin x) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,fold,eval₂Hom_C,eval_C]
      change value h (AddMonoidAlgebra.single 0 b) = b
      rw [value_single]
      simp
    · intro a
      rw [RingHom.comp_apply,fold,eval₂Hom_X',eval_X,value_variable]
  exact DFunLike.congr_fun e P

end Growth.ScalarGrid.Laurent

end

/-! A Laurent polynomial with exact jets at the sampled centers. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open Growth.ScalarGrid.Sublist (Pair twin)
open MvPolynomial
variable {k : ℕ}

open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Row (totalMass totalDegreeCost)
open Growth.ScalarGrid.Sublist (scaleAt paired_selector)
variable {x : Fin k → ℂ} {P : MvPolynomial (Pair k) ℂ} {n : ℕ}

theorem fold_vanish (h : ∀ i, x i ≠ 0) (e : P ∈ (atPoint (twin x))^n) :
    fold P ∈ (RingHom.ker (value h))^n := by
  have le : Ideal.map fold (atPoint (twin x)) ≤ RingHom.ker (value h) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro Q hq
    rw [Ideal.mem_comap,RingHom.mem_ker,value_fold]
    exact mem_at.mp hq
  have s := Ideal.mem_map_of_mem fold e
  rw [Ideal.map_pow] at s
  exact pow_le_pow_left' le n s

variable {α : Type} [Fintype α] [DecidableEq α] {N A L J p : ℕ}
    {Z : α → Fin N → ℂ} {r : α → ℕ} {D ε : ℝ}

theorem selector (c : ∀ i, Controlled (r i) (Z i) ε) (φ : α → Fin k ↪ Fin N)
    (dist : Function.Injective (fun i => Z i ∘ φ i))
    (rl : ∀ i, r i ≤ L) (ap : 0 < A) (kp : 0 < k)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ))
    (budget : k ≤ A^2*J) (pow : k*L ≤ 2^p)
    (de : ∀ i, totalDegreeCost (r i) L A J k p ≤ D)
    (small : Row.error k J A L * liftCost J (scaleAt k L D) ≤ 1/2)
    (i : α) :
    ∃ (Q : LP k) (nz : ∀ j a, (Z j ∘ φ j) a ≠ 0),
      (∀ j, Q-(if j = i then 1 else 0) ∈ (RingHom.ker (value (nz j)))^(J+1)) ∧
      (degree Q:ℝ) ≤ D + ↑J ∧ weight Q ≤ totalMass k J L * liftCost J (scaleAt k L D) * 2 := by
  obtain ⟨Y,ok,d,cost⟩ := paired_selector c φ dist rl ap kp room budget pow de small i
  have nz : ∀ j a, (Z j ∘ φ j) a ≠ 0 := by
    intro j a
    exact norm_ne_zero_iff.mp (by rw [Function.comp_apply,(c j).unit]; norm_num)
  refine ⟨fold Y,nz,fun j => ?_,(Nat.cast_le.mpr (fold_degree Y)).trans d,
    (fold_cost Y).trans cost⟩
  have h := fold_vanish (nz j) (ok j)
  rw [map_sub] at h
  split <;> rename_i u
  · rwa [ite_eq_left u,map_one] at h
  · rwa [ite_eq_right u,map_zero] at h

end Growth.ScalarGrid.Laurent

end
