/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverRoots

/-! The product of univariate averaging polynomials has explicit degree and cost. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def mesh (w : σ → ℂ) (S : Finset σ) (L p : ℕ) : Poly :=
  ∏ i ∈ S, box (16*L) (variableRatio w i) ^ p

variable {w z : σ → ℂ} {S : Finset σ} {L s p : ℕ} {t : ℝ}

theorem mesh_mass (w : σ → ℂ) (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (S : Finset σ) (p : ℕ) :
    mass (mesh w S L p) ≤ 1 := by
  unfold mesh
  apply (mass_prod _ _).trans
  apply (compare_prod (g := fun _ => (1:ℝ)) (fun _ _ => mass_nonneg _) ?_).trans
  · simp
  intro i _
  exact (mass_pow _ _).trans (pow_le_one₀ (mass_nonneg _)
    (box_mass (by positivity) (ratio_mass (u i))))

theorem mesh_one (w : σ → ℂ) (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (S : Finset σ) (p : ℕ) :
    eval w (mesh w S L p) = 1 := by
  rw [mesh,map_prod]
  apply prod_eq_one
  intro i _
  have nz : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [u]; norm_num)
  rw [map_pow,box_one (by positivity) (by rw [ratio_eval,div_self nz]),one_pow]

theorem mesh_degree (w : σ → ℂ) (S : Finset σ) (L p : ℕ) :
    (mesh w S L p).totalDegree ≤ S.card*(p*(16*L)) := by
  unfold mesh
  apply (degree_prod _ _).trans
  refine (sum_le_sum (g := fun _ => p*(16*L)) ?_).trans ?_
  · intro i _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (box_degree _ (ratio_degree _ _)))
  · rw [sum_const,smul_eq_mul]

theorem zoom_atom (w z : σ → ℂ) (i : σ) (L p : ℕ) (t : ℝ) (x : roots s) (same : x.val = z i) :
    mass (zoom z t (box (16*L) (variableRatio w i)) ^ p) ≤ atom w i L p s t x := by
  apply (mass_pow _ _).trans
  unfold atom
  rw [box_shift,box_shift,variableRatio,map_mul,map_mul,zoom_C,zoom_C,zoom_X,zoom_X,same]

def column (w : σ → ℂ) (S : Finset σ) (L p s : ℕ) (t : ℝ) (a : ↥S → roots s) : ℝ :=
  ∏ i, atom w i.val L p s t (a i)

theorem column_nn (w : σ → ℂ) (S : Finset σ) (L p s : ℕ) (t : ℝ) (a : ↥S → roots s) :
    0 ≤ column w S L p s t a := prod_nonneg fun _ _ => atom_nonneg _ _ _ _ _ _ _

theorem mesh_compare (w z : σ → ℂ) (S : Finset σ) (L p : ℕ) (t : ℝ)
    (a : ↥S → roots s) (sameAt : ∀ i : S, (a i).val = z i.val) :
    mass (zoom z t (mesh w S L p)) ≤ column w S L p s t a := by
  rw [mesh,← prod_attach,attach_eq_univ,map_prod]
  simp_rw [map_pow]
  exact (mass_prod _ _).trans (compare_prod (fun _ _ => mass_nonneg _)
    (fun i _ => zoom_atom _ _ _ _ _ _ (a i) (sameAt i)))

end Growth.ScalarGrid.Row

end

/-! Summation over a product grid and restriction to an arbitrary family of distinct centres. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {L p s : ℕ} {t : ℝ} {w : σ → ℂ} {S : Finset σ}

structure GridBudget (k L p : ℕ) (t : ℝ) : Prop where
  pos : 0 ≤ t
  small : (↑(16*L):ℝ)*t ≤ 1/2
  power : k*L ≤ 2^p
  thin : (k:ℝ)*(p*(↑(16*L)*t)) ≤ 1

theorem column_sum [DecidableEq σ] (u : ∀ i, ‖w i‖ = 1)
    (sp : 0 < s) (sl : s ≤ L) (b : GridBudget S.card L p t) :
    ∑ a, column w S L p s t a ≤ Real.exp 2 := by
  have id : (∑ a, column w S L p s t a) = ∏ i : S, ∑ x, atom w i.val L p s t x :=
    (Fintype.prod_sum (fun i : S => atom w i.val L p s t)).symm
  rw [id]
  refine le_trans (b := ∏ _i : S, Real.exp (perCoordinate L p t)) ?_ ?_
  · apply compare_prod
    · exact fun i _ => sum_nonneg (fun x _ => atom_nonneg w i.val L p s t x)
    · exact fun i _ => atom_bound u i.val p sp sl b.pos b.small
  rw [prod_const,card_univ,Fintype.card_coe,← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (atom_price b.power b.thin)

variable {α : Type*} {z : α → σ → ℂ} {F : Finset α}

def Distinct (z : α → σ → ℂ) (S : Finset σ) (F : Finset α) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, (∀ i ∈ S, z a i = z b i) → a = b

theorem grid_bound (u : ∀ i, ‖w i‖ = 1) (sp : 0 < s) (sl : s ≤ L)
    (b : GridBudget S.card L p t) (h : Distinct z S F)
    (all : ∀ a ∈ F, ∀ i ∈ S, z a i ^ s = 1) :
    ∑ a ∈ F, mass (zoom (z a) t (mesh w S L p)) ≤ Real.exp 2 := by
  classical
  let e (a : F) (i : S) : roots s :=
    ⟨z a.val i.val, (Polynomial.mem_nthRootsFinset sp _).mpr (all _ a.property _ i.property)⟩
  have inj : Function.Injective e := by
    intro x y eq
    apply Subtype.ext
    apply h _ x.property _ y.property
    intro i hi
    exact congrArg Subtype.val (congrFun eq ⟨i,hi⟩)
  rw [← sum_attach,attach_eq_univ]
  apply le_trans _ (column_sum u sp sl b)
  exact sum_le_sum_of_injOn e inj.injOn (subset_univ _)
    (fun a _ => mesh_compare _ _ _ _ _ _ (e a) (fun _ => rfl))
    (fun a _ _ => column_nn _ _ _ _ _ _ _)

end Growth.ScalarGrid.Row

end

/-! One geometric polynomial makes the column of errors summable over all assigned orders. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {w : σ → ℂ} {S : Finset σ} {L p : ℕ} {t : ℝ}
    {α : Type*} {z : α → σ → ℂ} {F : Finset α}

theorem Distinct.subset {D : Finset α} (h : Distinct z S F) (d : D ⊆ F) :
    Distinct z S D := fun x hx y hy => h x (d hx) y (d hy)

structure Orders (z : α → σ → ℂ) (S : Finset σ) (F : Finset α) (L : ℕ) (ord : α → ℕ)
    : Prop where
  pos : ∀ a ∈ F, 0 < ord a
  upper : ∀ a ∈ F, ord a ≤ L
  powers : ∀ a ∈ F, ∀ i ∈ S, z a i ^ ord a = 1

theorem mesh_all (u : ∀ i, ‖w i‖ = 1) (b : GridBudget S.card L p t)
    (h : Distinct z S F) {ord : α → ℕ} (e : Orders z S F L ord) :
    ∑ a ∈ F, mass (zoom (z a) t (mesh w S L p)) ≤ L*Real.exp 2 := by
  let M := (range (L+1)).erase 0
  have count : M.card = L := by
    rw [show M = (range (L+1)).erase 0 from rfl,
      card_erase_of_mem (mem_range.mpr (Nat.succ_pos L)),card_range]
    omega
  have o : ∀ a ∈ F, ord a ∈ M := fun a ha => mem_erase.mpr
    ⟨(e.pos a ha).ne',mem_range.mpr (Nat.lt_succ_of_le (e.upper a ha))⟩
  rw [← sum_fiberwise_of_maps_to o]
  refine (sum_le_sum (g := fun _ => Real.exp 2) ?_).trans ?_
  · intro s hs
    obtain ⟨nz,lt⟩ := mem_erase.mp hs
    apply grid_bound u (Nat.pos_of_ne_zero nz) (Nat.lt_succ_iff.mp (mem_range.mp lt)) b
      (h.subset (filter_subset _ _))
    intro a ha i hi
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    rw [← eq]
    exact e.powers a ha i hi
  · rw [sum_const,count,nsmul_eq_mul]

end Growth.ScalarGrid.Row

end

/-! An explicit common weight works for the three polynomial factors. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {k L A J r p : ℕ} {S : Finset σ} {w : σ → ℂ} {t : ℝ}

def totalDegreeCost (r L A J k p : ℕ) : ℝ :=
  totalPrice r L A J + ↑(k*L) + ↑(k*(p*(16*L)))

def totalMass (k J L : ℕ) : ℝ :=
  allowanceMass k J * 7^(k*L)

def error (k J A L : ℕ) : ℝ :=
  damped k J A * (L*Real.exp 2)

def radius (r L A J k p : ℕ) : ℝ :=
  (1+(↑(k*L):ℝ)^2+totalPrice r L A J + 2*↑(16*L) + ↑(k*(p*(16*L))))⁻¹

theorem budgets (r L J : ℕ) (ap : 0 < A) (pow : k*L ≤ 2^p) :
    let t := radius r L A J k p
    0 < t ∧ CostRange r L A J k t ∧ GridBudget k L p t := by
  have a := price_positive r L J ap
  let D := 1+(↑(k*L):ℝ)^2+totalPrice r L A J + 2*↑(16*L) + ↑(k*(p*(16*L)))
  have pos : 0 < D := by unfold D; positivity
  have w : (0:ℝ) ≤ ↑(16*L) := by positivity
  have v : (0:ℝ) ≤ ↑(k*(p*(16*L))) := by positivity
  have q := sq_nonneg (↑(k*L):ℝ)
  have b : (↑(k*L):ℝ)^2 ≤ D := by unfold D; linarith only [a,w,v]
  have c : totalPrice r L A J ≤ D := by unfold D; linarith only [q,v,w]
  have d : (↑(16*L):ℝ) ≤ 1/2*D := by unfold D; linarith only [q,a,v]
  have e : (↑(k*(p*(16*L))):ℝ) ≤ D := by unfold D; linarith only [q,w,a]
  have short {x : ℝ} (u : x ≤ D) : x*D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul]; exact u
  change 0 < D⁻¹ ∧ CostRange r L A J k D⁻¹ ∧ GridBudget k L p D⁻¹
  refine ⟨inv_pos.mpr pos,⟨by positivity,short b,short c⟩,by positivity,?_,pow,?_⟩
  · rwa [← div_eq_mul_inv,div_le_iff₀ pos]
  · simpa only [Nat.cast_mul,mul_assoc] using short e

theorem mesh_center (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (b : GridBudget S.card L p t) :
    mass (zoom w t (mesh w S L p)) ≤ Real.exp 1 := by
  apply le_trans _ (mul_le_of_le_one_left (Real.exp_pos 1).le (mesh_mass w u lp S p))
  apply zoom_unit b.pos u
  have e : ((mesh w S L p).totalDegree:ℝ) ≤ ↑(S.card*(p*(16*L))) := by
    exact_mod_cast mesh_degree w S L p
  apply (mul_le_mul_of_nonneg_right e b.pos).trans
  simpa only [Nat.cast_mul,mul_assoc] using b.thin

end Growth.ScalarGrid.Row

end

/-! Summable off-diagonal representatives modulo the powers of point ideals. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {J L k p A : ℕ} {w : σ → ℂ} {S : Finset σ} {t : ℝ} {P : MvPolynomial σ ℂ}
    {α : Type*} {z : α → σ → ℂ} {F : Finset α} {ord : α → ℕ}

theorem damped_nonneg (k J A : ℕ) : 0 ≤ damped k J A := by
  unfold damped allowanceMass
  positivity

def representative (P M : Poly) (J : ℕ) (z : σ → ℂ) : Poly :=
  open Classical in if P ∈ (atPoint z)^(J+1) then 0 else P*M

theorem repr_ok (P M : Poly) (J : ℕ) (z : σ → ℂ) :
    P*M-representative P M J z ∈ (atPoint z)^(J+1) := by
  unfold representative
  split
  · rename_i h
    rw [sub_zero]
    exact Ideal.mul_mem_right _ _ h
  · rw [sub_self]
    exact Submodule.zero_mem _

theorem repr_mass (P M : Poly) (J : ℕ) (z : σ → ℂ) {u : ℝ} (up : 0 ≤ u)
    (h : P ∈ (atPoint z)^(J+1) ∨ mass (zoom z t P) ≤ u) :
    mass (zoom z t (representative P M J z)) ≤ u * mass (zoom z t M) := by
  unfold representative
  split
  · rw [map_zero,mass_zero]
    exact mul_nonneg up (mass_nonneg _)
  · rename_i no
    rw [map_mul]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right (h.resolve_left no) (mass_nonneg _))

theorem repr_total (u : ∀ i, ‖w i‖ = 1) (b : GridBudget S.card L p t)
    (h : Distinct z S F) (e : Orders z S F L ord)
    (point : ∀ a ∈ F, P ∈ (atPoint (z a))^(J+1) ∨ mass (zoom (z a) t P) ≤ damped S.card J A) :
    ∑ a ∈ F, mass (zoom (z a) t (representative P (mesh w S L p) J (z a))) ≤
    error S.card J A L := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mesh_all u b h e) (damped_nonneg S.card J A))
  rw [mul_sum]
  exact sum_le_sum fun a ha => repr_mass _ _ _ _ (damped_nonneg _ _ _) (point a ha)

end Growth.ScalarGrid.Row

end
