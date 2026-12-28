/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetShiftInverse

/-! A quantitative theorem for arbitrary simultaneous Taylor data. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {α : Type} [Fintype α] [DecidableEq α]

structure Frame (w : α → σ → ℂ) (J : ℕ) (t D M E : ℝ) (i : α) (P R : Poly)
    (V : (σ → ℂ) → Poly) : Prop where
  one : eval (w i) R = 1
  same : P-R ∈ (atPoint (w i))^(J+1)
  bound : (P.totalDegree:ℝ) ≤ D
  price : mass P ≤ M
  cheap : mass (zoom (w i) t R) ≤ Real.exp 1 * 2 * Real.exp 1
  replace : ∀ z : σ → ℂ, P-V z ∈ (atPoint z)^(J+1)
  others : ∑ j ∈ univ.erase i, mass (zoom (w j) t (V (w j))) ≤ E

variable {w : α → σ → ℂ} {J : ℕ} {t D M E : ℝ}

theorem interpolate [Fintype σ] (u : ∀ i k, ‖w i k‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (d : 0 ≤ D) (m : 0 ≤ M) (bound : E * liftCost J t ≤ 1/2)
    (f : ∀ i, ∃ P R V, Frame w J t D M E i P R V) (y : α → Block σ J) :
    ∃ Q : Poly, (∀ i, jet J (w i) t Q = y i) ∧ (Q.totalDegree:ℝ) ≤ D + ↑J ∧
      mass Q ≤ M * liftCost J t * (2 * size y) := by
  choose P R V h using f
  let H := fun i => column J (w i) t (P i) (R i)
  have center : ∀ i q, jet J (w i) t (H i q) = q :=
    fun i q => column_center p (h i).one (h i).same q
  have off : ∀ j q, ∑ i ∈ univ.erase j, mass (jet J (w i) t (H j q)).val ≤ (1/2)*mass q.val := by
    intro j q
    exact (column_other (u j) p a (h j).cheap q (fun i _ => u i) (h j).replace
      (h j).others).trans (mul_le_mul_of_nonneg_right bound (mass_nonneg _))
  obtain ⟨q,hq,hsize⟩ := solve (small_action w t H center off) y
  refine ⟨assemble H q,fun i => congrFun hq i,?_,?_⟩
  · apply assemble_degree H (by positivity)
    intro i v
    have l : ((H i v).totalDegree:ℝ) ≤ ((P i).totalDegree:ℝ) + ↑J := by
      exact_mod_cast column_degree (w i) t (P i) (R i) v
    exact l.trans (add_le_add_left (h i).bound _)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hsize (mul_nonneg m (liftCost_pos J p).le))
    apply assemble_mass H
    intro i v
    exact (column_mass (u i) p a (h i).cheap (P i) v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i).price
        (liftCost_pos J p).le) (mass_nonneg _))

end Growth.ScalarGrid.TaylorJet

end

/-! The normalized single-center targets, and positivity of the mismatch for all other centers. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (mismatch)
open Growth.ScalarGrid.Row (Distinct)

variable {α : Type} [Fintype α] [DecidableEq α] {J : ℕ}

def unitBlock (σ : Type) (J : ℕ) : Block σ J :=
  ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩

def target (σ : Type) (J : ℕ) (i : α) (j : α) : Block σ J := if j = i then unitBlock σ J else 0

theorem target_size (σ : Type) (J : ℕ) (i : α) : size (target σ J i) = 1 := by
  rw [size,sum_eq_single i]
  · rw [target,ite_eq_left rfl]
    exact mass_one
  · intro j _ h
    rw [target,ite_eq_right h,Submodule.coe_zero,mass_zero]
  · intro h
    exact (h (mem_univ _)).elim

omit [Fintype α] in
theorem target_val (σ : Type) (J : ℕ) (i j : α) :
    (target σ J i j).val = if j = i then (1 : MvPolynomial σ ℂ) else 0 := by
  rw [target]
  split <;> rfl

variable {w : α → σ → ℂ} {t D M E : ℝ} {S : Finset σ}

theorem select [Fintype σ] (u : ∀ i k, ‖w i k‖ = 1) (p : 0 < t) (a : t ≤ 1)
    (d : 0 ≤ D) (m : 0 ≤ M) (bound : E * liftCost J t ≤ 1/2)
    (f : ∀ i, ∃ P R V, Frame w J t D M E i P R V) (i : α) :
    ∃ Q : Poly, (∀ j, cut J (zoom (w j) t Q) = if j = i then 1 else 0) ∧
      (Q.totalDegree:ℝ) ≤ D + ↑J ∧ mass Q ≤ M * liftCost J t * 2 := by
  obtain ⟨Q,e,deg,c⟩ := interpolate u p a d m bound f (target σ J i)
  rw [target_size,mul_one] at c
  refine ⟨Q,fun j => ?_,deg,c⟩
  rw [← jet_val,e,target_val]

theorem other (dist : Distinct w S univ) {i j : α} (hj : j ∈ univ.erase i) :
    0 < (mismatch (w i) (w j) S).card := by
  by_contra bad
  apply (mem_erase.mp hj).1
  apply dist _ (mem_univ j) _ (mem_univ i)
  intro k hk
  by_contra ne
  exact bad (card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,ne⟩⟩)

end Growth.ScalarGrid.TaylorJet

end

/-! Converting the simultaneous error estimate into exact Taylor separation. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Row (Distinct totalDegreeCost totalMass GridBudget)

variable [Fintype σ] {α : Type} [Fintype α] [DecidableEq α]
  {w : α → σ → ℂ} {m : σ → σ} {S : Finset σ} {r : α → ℕ} {L A J p : ℕ} {ε D t : ℝ}

theorem controlled_frame (c : ∀ i, Controlled (r i) (w i) ε) (h : ∀ i, Paired m (w i) S)
    (dist : Distinct w S univ) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J)
    (de : ∀ i, totalDegreeCost (r i) L A J S.card p ≤ D)
    (good : ∀ i, CostRange (r i) L A J S.card t) (g : GridBudget S.card L p t) (i : α) :
    ∃ P R V, Frame w J t D (totalMass S.card J L) (Row.error S.card J A L) i P R V := by
  obtain ⟨P,R,V,e,v,b⟩ := Row.simultaneous (c i) (h i) (rl i) ap k room budget p
  refine ⟨P,R,V,e.center,e.same,e.degree.trans (de i),e.cost,e.local_bound t (good i) g,v,?_⟩
  exact b α w (univ.erase i) r (dist.subset (erase_subset _ _)) (fun j _ => rl j)
    (fun j _ => c j) (fun j _ => h j) (fun _ hj => other dist hj) t (good i) g

theorem controlled_selector (c : ∀ i, Controlled (r i) (w i) ε) (h : ∀ i, Paired m (w i) S)
    (dist : Distinct w S univ) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (room : 8*((Fintype.card σ:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2*J)
    (de : ∀ i, totalDegreeCost (r i) L A J S.card p ≤ D)
    (good : ∀ i, CostRange (r i) L A J S.card t) (g : GridBudget S.card L p t)
    (tp : 0 < t) (ta : t ≤ 1) (small : Row.error S.card J A L * liftCost J t ≤ 1/2)
    (i : α) :
    ∃ Q : Poly, (∀ j, cut J (zoom (w j) t Q) = if j = i then 1 else 0) ∧
      (Q.totalDegree:ℝ) ≤ D + ↑J ∧ mass Q ≤ totalMass S.card J L * liftCost J t * 2 := by
  have pd : 0 ≤ D := by
    apply le_trans _ (de i)
    have pr := price_positive (r i) L J ap
    unfold totalDegreeCost
    positivity
  have pm : 0 ≤ totalMass S.card J L := by unfold totalMass allowanceMass; positivity
  exact select (fun j => (c j).unit) tp ta pd pm small
    (controlled_frame c h dist rl ap k room budget de good g) i

end Growth.ScalarGrid.TaylorJet

end
