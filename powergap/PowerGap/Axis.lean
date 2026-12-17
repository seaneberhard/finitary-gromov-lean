/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Fix

/-! Spectral subspaces cut out by a finite list of indices and elementary operator norm estimates in a basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule
open scoped RealInnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem entry_le (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) (i j : ι) :
    |⟪b i, T (b j)⟫| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one,one_mul]
  exact (T.le_opNorm _).trans (by rw [b.orthonormal.norm_eq_one,mul_one])

theorem onb_bound (b : OrthonormalBasis ι ℝ E) (x : E) {e : ℝ}
    (h : ∀ i, |⟪b i, x⟫| ≤ e) : ‖x‖ ≤ Fintype.card ι * e := by
  calc
    _ = ‖∑ i, ⟪b i,x⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ _i : ι, e := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
      rw [norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]
      exact h i)
    _ = _ := by simp

theorem entry_bound (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) {e : ℝ}
    (pos : 0 ≤ e) (h : ∀ i j, |⟪b i, T (b j)⟫| ≤ e) :
    ‖T‖ ≤ (Fintype.card ι : ℝ)^2 * e := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    _ = ‖T (∑ i, ⟪b i,x⟫ • b i)‖ := by rw [b.sum_repr']
    _ ≤ ∑ _i : ι, ‖x‖ * (Fintype.card ι * e) := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [map_smul,norm_smul]
      have hx : ‖⟪b i,x⟫‖ ≤ ‖x‖ :=
        (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.norm_eq_one,one_mul])
      exact mul_le_mul hx (onb_bound b _ (fun j => h j i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

def axis (b : OrthonormalBasis ι ℝ E) (s : Finset ι) :=
  Submodule.span ℝ (Set.range fun i : s => b i)

theorem axis_rank (b : OrthonormalBasis ι ℝ E) (s : Finset ι) :
    finrank ℝ (axis b s) = s.card := by
  have h := b.orthonormal.linearIndependent.comp (fun i : s => (i : ι)) Subtype.val_injective
  exact (finrank_span_eq_card h).trans (Fintype.card_coe s)

variable [FiniteDimensional ℝ E]

theorem axis_compl_rank (b : OrthonormalBasis ι ℝ E) (s : Finset ι) :
    s.card + finrank ℝ (axis b s)ᗮ = Fintype.card ι := by
  rw [← axis_rank b s,finrank_add_finrank_orthogonal,finrank_eq_card_basis b.toBasis]

theorem axis_proj [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (i : ι) :
    (axis b s).starProjection (b i) = (if i ∈ s then (1:ℝ) else 0) • b i := by
  split
  next hi =>
    rw [one_smul,starProjection_eq_self_iff]
    exact subset_span ⟨(⟨i,hi⟩:s),rfl⟩
  next hi =>
    rw [zero_smul,starProjection_apply_eq_zero_iff]
    have le : axis b s ≤ (ℝ ∙ b i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      exact b.orthonormal.inner_eq_zero (fun eq => hi (eq ▸ j.prop))
    intro v hv
    exact mem_orthogonal_singleton_iff_inner_left.mp (le hv)

end BGT.Gap.Power.Rotations
