/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MultiGram

/-! At a set of marked slots the only remaining cost is the squared Hilbert–Schmidt norm of the corresponding row covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def splitSet (s : Finset I) (D : Type) :
    (I → D) ≃ (s → D) × ({i // i ∉ s} → D) :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => D)

def splitAt (i : I) (D : Type) :
    (I → D) ≃ D × ({j // j ≠ i} → D) := Equiv.piSplitAt i (fun _ => D)

omit [Fintype D] in
theorem same_slots (s : Finset I) (p : (I → D) × (I → D)) :
    ∏ i ∈ univ \ s, diag (p.1 i) (p.2 i) = same (splitSet s D) p := by
  rw [prod_subtype _ (p := fun i => i ∉ s) (by simp)]
  exact diag_prod (fun i : {i // i ∉ s} => p.1 i) (fun i : {i // i ∉ s} => p.2 i)

theorem piece_cut (M : Type) [Fintype M] [DecidableEq M] (s : Finset I) :
    piece (D := D) M s = restrictK (splitSet s D) (kprod M) := by
  funext p q
  rw [piece,prod_mul_distrib,same_slots,same_slots,mul_comm]
  congr 1
  rw [prod_subtype _ (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  rfl

omit [Fintype D] in
theorem same_single (i : I) (p : (I → D) × (I → D)) :
    ∏ j ∈ univ \ ({i} : Finset I), diag (p.1 j) (p.2 j) = same (splitAt i D) p := by
  rw [prod_subtype _ (p := fun j => j ≠ i) (by simp)]
  exact diag_prod (fun j : {j // j ≠ i} => p.1 j) (fun j : {j // j ≠ i} => p.2 j)

def oneK (M : Type) [Fintype M] [DecidableEq M] (p q : D × D) :=
  cov M p.1 p.2 q.1 q.2

theorem oneK_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] :
    KernelBound (oneK (D := D) M) (2 / (Fintype.card M : ℝ)) := by
  refine ⟨fun p q => cov_symm _ _ _ _ _,fun p q => cov_nonneg _ _ _ _ _,fun p => ?_⟩
  rw [Fintype.sum_prod_type]
  exact cov_sum M p.1 p.2

theorem piece_one (M : Type) [Fintype M] [DecidableEq M] (i : I) :
    piece (D := D) M {i} = restrictK (splitAt i D) (oneK M) := by
  funext p q
  rw [piece,prod_singleton,prod_mul_distrib,same_single,same_single,mul_comm]
  rfl

def due (β θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then β*θ else β^k

theorem piece_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {θ : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (s : Finset I) (ne : s ≠ ∅) :
    quad (piece M s) (pairs v) ≤ due (2 / (Fintype.card M : ℝ)) θ s.card := by
  rw [due,ite_eq_right (card_eq_zero.not.mpr ne)]
  split
  next e =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [piece_one,contract_quad]
    exact ((oneK_bound M).control _).trans (mul_le_mul_of_nonneg_left (small i) (by positivity))
  rw [piece_cut,contract_quad]
  refine ((kprod_bound M).control _).trans ?_
  rw [Fintype.card_coe]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (purity_le (splitSet s D) v).trans ((pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))

end Sketch
end BGT.Gap.Power.Rotations
