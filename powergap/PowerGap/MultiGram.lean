/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Contract

/-! Factor the variance kernel for independent sign tables over the subsets of slots that contribute a centered fluctuation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D M E : Type} [Fintype I] [DecidableEq I] [DecidableEq D]
  [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (u : I → Table M D) (p : (I → D) × (I → D)) :=
  ∏ i, gram (u i) (p.1 i) (p.2 i)

def kprod [Fintype D] (M : Type) [Fintype M] [DecidableEq M]
    (p q : (I → D) × (I → D)) :=
  ∏ i, cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)

omit [DecidableEq I] in
theorem diag_prod (a b : I → D) :
    ∏ i, diag (a i) (b i) = diag a b := by
  by_cases e : a = b
  · subst b
    simp
  obtain ⟨i,ne⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (by simp [diag,ne])]
  simp [diag,e]

variable [Fintype D]

theorem mean_weight (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight u p) = diag p.1 p.2 := by
  unfold weight
  rw [mean_prod (fun i v => gram v (p.1 i) (p.2 i))]
  simp only [mean_gram,diag_prod]

theorem kprod_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p : (I → D) × (I → D)) :
    ∑ q, kprod M p q ≤ (2 / (Fintype.card M : ℝ)) ^ Fintype.card I := by
  let f := fun (i : I) a b => cov M (p.1 i) (p.2 i) a b
  have r (a : I → D) : ∑ b : I → D, kprod M p (a,b) = ∏ i, ∑ x, f i (a i) x :=
    (Fintype.prod_sum (fun i x => f i (a i) x)).symm
  rw [Fintype.sum_prod_type]
  simp_rw [r]
  rw [← Fintype.prod_sum (fun i y => ∑ x, f i y x)]
  rw [show Fintype.card I = #(univ : Finset I) from card_univ.symm,← prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => sum_nonneg fun x _ =>
    cov_nonneg _ _ _ _ _) (fun i _ => cov_sum M (p.1 i) (p.2 i))

theorem kprod_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] :
    KernelBound (kprod (I := I) (D := D) M) ((2 / (Fintype.card M : ℝ)) ^ Fintype.card I) := by
  exact ⟨fun p q => prod_congr rfl fun i _ => cov_symm _ _ _ _ _,
    fun p q => prod_nonneg fun i _ => cov_nonneg _ _ _ _ _,kprod_total M⟩

def piece (M : Type) [Fintype M] [DecidableEq M] (s : Finset I)
    (p q : (I → D) × (I → D)) : ℝ :=
  (∏ i ∈ s, cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)) *
    ∏ i ∈ univ \ s, (diag (p.1 i) (p.2 i)*diag (q.1 i) (q.2 i))

theorem piece_empty (M : Type) [Fintype M] [DecidableEq M] (p q : (I → D) × (I → D)) :
    piece M ∅ p q = diag p.1 p.2 * diag q.1 q.2 := by
  simp [piece,prod_mul_distrib,diag_prod]

theorem weight_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p q : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight u p * weight u q)
      - diag p.1 p.2 * diag q.1 q.2 =
        ∑ s ∈ univ.powerset.erase ∅, piece M s p q := by
  let f := fun i => cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)
  let g := fun i => diag (p.1 i) (p.2 i)*diag (q.1 i) (q.2 i)
  have fg (i) : (univ.expect fun v : Table M D =>
      gram v (p.1 i) (p.2 i) * gram v (q.1 i) (q.2 i)) = f i+g i := by
    simp only [f,g,cov,sub_add_cancel]
  simp only [weight,← prod_mul_distrib]
  rw [mean_prod (fun i (v : Table M D) =>
    gram v (p.1 i) (p.2 i) * gram v (q.1 i) (q.2 i))]
  simp_rw [fg]
  rw [prod_add, sum_erase_eq_sub (by simp), piece_empty]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
