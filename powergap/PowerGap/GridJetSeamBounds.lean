/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeamValue

/-! Elementary estimates for the degree and coefficient norm of a sum or product. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

theorem mass_nat (n : ℕ) : mass (n : Poly) = n := by
  simpa only [map_natCast, Complex.norm_natCast] using (mass_C (σ := σ) n)

theorem degree_nat (n : ℕ) : (n : Poly).totalDegree = 0 := by
  simpa only [map_natCast] using (totalDegree_C (σ := σ) (n : ℂ))

theorem degree_sub (P Q : Poly) : (P-Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  have n := totalDegree_mul (C (-1) : Poly) Q
  rw [totalDegree_C, zero_add, map_neg, map_one, neg_one_mul] at n
  exact max_le_max le_rfl n

theorem mass_pow (P : Poly) (j : ℕ) : mass (P^j) ≤ mass P ^ j := by
  induction j with
  | zero => simp [mass_one]
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _))

variable {α : Type*}

theorem degree_sum {S : Finset α} {D : ℕ} {f : α → MvPolynomial σ ℂ}
    (h : ∀ i ∈ S, (f i).totalDegree ≤ D) :
    (∑ i ∈ S, f i).totalDegree ≤ D := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, totalDegree_zero]; exact Nat.zero_le _
  | @insert a S ha ih =>
    rw [sum_insert ha]
    refine (totalDegree_add _ _).trans (max_le (h a (mem_insert_self a S)) ?_)
    apply ih
    intro i hi
    exact h i (mem_insert.mpr (Or.inr hi))

theorem degree_prod (S : Finset α) (f : α → Poly) :
    (∏ i ∈ S, f i).totalDegree ≤ ∑ i ∈ S, (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem mass_prod (S : Finset α) (f : α → Poly) :
    mass (∏ i ∈ S, f i) ≤ ∏ i ∈ S, mass (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass_one]
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg _))

end Growth.ScalarGrid.Seam

end

/-! A binomial estimate independent of the number of variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

theorem complement (x : Poly) (h : mass x ≤ 1) : mass (1-x) ≤ 2 := by
  have c := mass_sub 1 x
  rw [mass_one] at c
  linarith

theorem basis_deg (x : Poly) {n r : ℕ} (h : r ≤ n) :
    (basis n x r).totalDegree ≤ n*x.totalDegree := by
  unfold basis
  apply (totalDegree_mul _ _).trans
  rw [degree_nat, add_zero]
  apply (totalDegree_mul _ _).trans
  have d : (1-x).totalDegree ≤ x.totalDegree := by
    exact (degree_sub 1 x).trans (by simp)
  have e := (totalDegree_pow (1-x) (n-r)).trans (Nat.mul_le_mul_left _ d)
  exact (Nat.add_le_add (totalDegree_pow x r) e).trans (by rw [← add_mul, Nat.add_sub_of_le h])

theorem basis_mass (x : Poly) (h : mass x ≤ 1) (n r : ℕ) :
    mass (basis n x r) ≤ (1:ℝ)^r * 2^(n-r) * n.choose r := by
  have first := (mass_pow x r).trans (pow_le_pow_left₀ (mass_nonneg _) h _)
  have second := (mass_pow (1-x) (n-r)).trans
    (pow_le_pow_left₀ (mass_nonneg _) (complement _ h) _)
  unfold basis
  apply (mass_mul _ _).trans
  rw [mass_nat]
  refine mul_le_mul_of_nonneg_right ((mass_mul _ _).trans ?_) (by positivity)
  exact mul_le_mul first second (mass_nonneg _) (by positivity)

theorem flat_deg (x : Poly) (j : ℕ) : (flat j x).totalDegree ≤ (2*j+1)*x.totalDegree := by
  apply degree_sum
  intro r hr
  apply basis_deg
  have := mem_range.mp hr
  omega

theorem flat_mass (x : Poly) (h : mass x ≤ 1) (j : ℕ) :
    mass (flat j x) ≤ (3:ℝ)^(2*j+1) := by
  calc
    _ ≤ ∑ r ∈ range (j+1), mass (basis (2*j+1) x r) := mass_sum _ _
    _ ≤ ∑ r ∈ range (2*j+1+1), mass (basis (2*j+1) x r) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => mass_nonneg _)
    _ ≤ (1+2:ℝ)^(2*j+1) := by
      rw [add_pow]
      exact sum_le_sum (fun r _ => basis_mass x h _ _)
    _ = _ := by norm_num

end Growth.ScalarGrid.Seam

end

/-! Linear costs for each difference and each factor of the Hamming selector. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

theorem piece_deg (x : Poly) (j : ℕ) :
    (piece j x).totalDegree ≤ (2*j+1)*x.totalDegree := by
  cases j with
  | zero => exact flat_deg x 0
  | succ j =>
    rw [piece]
    exact (degree_sub _ _).trans (max_le (flat_deg _ _) ((flat_deg _ _).trans
      (Nat.mul_le_mul_right _ (by omega))))

theorem piece_mass (x : Poly) (h : mass x ≤ 1) (j : ℕ) :
    mass (piece j x) ≤ 2*(3:ℝ)^(2*j+1) := by
  cases j with
  | zero =>
    apply (flat_mass x h 0).trans
    norm_num
  | succ j =>
    rw [piece, two_mul]
    apply (mass_sub _ _).trans
    exact add_le_add (flat_mass _ h _) ((flat_mass _ h _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))

variable {ι : Type*} [Fintype ι]

theorem layer_deg {D : ℕ} (b : ι → Poly) (hb : ∀ i, (b i).totalDegree ≤ D)
    (a : ℂ) (j : ℕ) : (layer b (C a) j).totalDegree ≤ (2*j+1)*D := by
  unfold layer
  apply (degree_sub _ _).trans
  refine max_le ?_ ((totalDegree_mul _ _).trans ?_)
  · split <;> simp
  · rw [totalDegree_C, zero_add]
    exact degree_sum (fun i _ => (piece_deg _ _).trans (Nat.mul_le_mul_left _ (hb i)))

theorem layer_mass (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 1) (a : ℂ)
    (ha : ‖a‖ ≤ 1) (j : ℕ) :
    mass (layer b (C a) j) ≤ (1+2*(Fintype.card ι:ℝ))*3^(2*j+1) := by
  have cnt : mass (∑ i, piece j (b i)) ≤ (Fintype.card ι:ℝ)*(2*3^(2*j+1)) := by
    apply (mass_sum _ _).trans
    apply (sum_le_sum (s := univ) (fun i _ => piece_mass (b i) (hb i) j)).trans
    simp
  unfold layer
  apply (mass_sub _ _).trans
  rw [add_mul,one_mul,mul_assoc, mul_left_comm (2:ℝ)]
  apply add_le_add
  · have pp : (1:ℝ) ≤ 3^(2*j+1) := one_le_pow₀ (by norm_num)
    split
    · exact mass_one.le.trans pp
    · exact mass_zero.le.trans (zero_le_one.trans pp)
  · apply (mass_mul _ _).trans
    rw [mass_C]
    exact (mul_le_of_le_one_left (mass_nonneg _) ha).trans cnt

end Growth.ScalarGrid.Seam

end

/-! Every retained term has degree at most three times the order in the cells. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

def recip (a : ℕ) : Poly := C (a:ℂ)⁻¹

theorem reciprocal (J : ℕ) : Reciprocal J (recip (σ := σ)) := by
  intro a pos _
  unfold recip
  have nz : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← map_natCast (C : ℂ →+* Poly) a, ← map_mul, inv_mul_cancel₀ nz, map_one]

theorem small_recip (a : ℕ) : ‖(↑(a+1):ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by simp)

variable {J : ℕ}

theorem allowance {f : Fin J → Fin (J+1)} (h : f ∈ kept (Fin J) J) :
    (∑ a, (2*(f a).val+1)) ≤ 3*J := by
  have mem := (mem_filter.mp h).2
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem menu (J : ℕ) : (kept (Fin J) J).card ≤ (J+1)^J := by
  have c := card_le_univ (kept (Fin J) J)
  simpa only [Fintype.card_fun, Fintype.card_fin] using c

theorem compare_prod {ι : Type*} {S : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (le : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha]
    have keep (i : ι) (hi : i ∈ S) : i ∈ insert a S := mem_insert.mpr (Or.inr hi)
    have nn := fun i hi => hf i (keep i hi)
    exact mul_le_mul (le a (mem_insert_self a S)) (ih nn (fun i hi => le i (keep i hi)))
      (prod_nonneg nn) ((hf a (mem_insert_self a S)).trans (le a (mem_insert_self a S)))

variable {ι : Type*} [Fintype ι]

def term (b : ι → Poly) {J : ℕ} (f : Fin J → Fin (J+1)) : Poly :=
  ∏ a, layer b (recip (a.val+1)) (f a).val

theorem term_degree {D : ℕ} {f : Fin J → Fin (J+1)} (h : f ∈ kept (Fin J) J)
    (b : ι → Poly) (hb : ∀ i, (b i).totalDegree ≤ D) :
    (term b f).totalDegree ≤ 3*J*D := by
  unfold term recip
  refine (degree_prod _ _).trans (le_trans (b := ∑ a, (2*(f a).val+1)*D) ?_ ?_)
  · exact sum_le_sum fun a _ => layer_deg b hb _ _
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (allowance h)

theorem term_mass {f : Fin J → Fin (J+1)} (h : f ∈ kept (Fin J) J)
    (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 1) :
    mass (term b f) ≤ (1+2*(Fintype.card ι:ℝ))^J * 3^(3*J) := by
  unfold term recip
  refine (mass_prod _ _).trans (le_trans (b := ∏ a, (1+2*(Fintype.card ι:ℝ))*3^(2*(f a).val+1)) ?_ ?_)
  · exact compare_prod (fun _ _ => mass_nonneg _) (fun a _ => layer_mass b hb _ (small_recip a.val) _)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (allowance h)) (by positivity)

end Growth.ScalarGrid.Seam

end

/-! A polynomial selector with exact common-grid jets and explicit bounds. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

def atPoint (z : σ → ℂ) : Ideal Poly := RingHom.ker (eval z)

theorem mem_at {z : σ → ℂ} {P : Poly} : P ∈ atPoint z ↔ eval z P = 0 := by
  exact RingHom.mem_ker

variable {ι : Type*} [Fintype ι]

def gate (b : ι → Poly) (J : ℕ) : Poly := selector b J recip

def allowanceMass (k J : ℕ) : ℝ :=
  ((J:ℝ)+1)^J * ((1+2*(k:ℝ))^J * 3^(3*J))

theorem gate_degree (J : ℕ) {D : ℕ} (b : ι → Poly)
    (hb : ∀ i, (b i).totalDegree ≤ D) : (gate b J).totalDegree ≤ 3*J*D := by
  unfold gate selector
  exact degree_sum fun _ h => term_degree h b hb

theorem gate_mass (J : ℕ) (b : ι → Poly) (hb : ∀ i, mass (b i) ≤ 1) :
    mass (gate b J) ≤ allowanceMass (Fintype.card ι) J := by
  let W := (1+2*(Fintype.card ι:ℝ))^J * 3^(3*J)
  change mass (∑ f ∈ kept (Fin J) J, term b f) ≤ ((J:ℝ)+1)^J * W
  refine (mass_sum _ _).trans ((sum_le_sum (g := fun _ => W) (fun f h => term_mass h b hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold W; positivity)
  exact_mod_cast menu J

theorem gate_jet [DecidableEq ι] {J : ℕ} {b : ι → Poly}
    {E : Finset ι} {z : σ → ℂ} (zero : ∀ i ∈ E, eval z (b i) = 0)
    (one : ∀ i ∉ E, eval z (b i) = 1) (few : E.card ≤ J) :
    gate b J - (if E.card = 0 then 1 else 0) ∈ (atPoint z)^(J+1) := by
  have p : Pattern (atPoint z) b E := by
    refine ⟨fun i hi => mem_at.mpr (zero i hi), ?_⟩
    intro i hi
    rw [mem_at,map_sub,map_one,one i hi,sub_self]
  exact p.jet (reciprocal J) few

theorem gate_at_center (J : ℕ) {b : ι → Poly} {w : σ → ℂ}
    (one : ∀ i, eval w (b i) = 1) : gate b J - 1 ∈ (atPoint w)^(J+1) := by
  classical
  simpa using gate_jet (J := J) (b := b) (z := w) (E := ∅) (by simp) (fun i _ => one i) (by simp)

end Growth.ScalarGrid.Seam

end
