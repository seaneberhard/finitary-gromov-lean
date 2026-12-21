/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineCompare

/-! One scalar works on the complement of the whole forbidden subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

def SliceNorm (P : Submodule ℝ E) (M : E →L[ℝ] E) (w : ℝ) : Prop :=
  ∀ x ∈ P, ‖M x‖ ≤ w*‖x‖

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.of_unit (f : ∀ x ∈ P, ‖x‖ = 1 → ‖M x‖ ≤ w) :
    SliceNorm P M w := by
  intro x g
  by_cases z : x = 0
  · simp [z]
  have p := norm_pos_iff.mpr z
  have l := f _ (P.smul_mem ‖x‖⁻¹ g) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  rwa [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    div_le_iff₀ p] at l

theorem field_in_slice (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) :
    x ∈ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry f
  have a (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal s (u hy))
  have v : forbidden J K Q ≤ (fieldLine J K x)ᗮ := by
    refine sup_le (sup_le u ?_) (sup_le ?_ ?_)
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.2
  exact perp_symmetry v (fieldLine_self _ _ _)

theorem GoodColumns.scalar (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) :
    ∃ A, LineScalar J K A ∧ ‖A‖ ≤ ‖M‖ ∧ SliceNorm (forbidden J K Q)ᗮ (M-A) (13*w) := by
  obtain ⟨x,f,u⟩ := perp_unit ((forbidden_rank J K Q).trans_lt (by omega))
  obtain ⟨A,a,e,_⟩ := g.at_unit (field_free s f) u
  refine ⟨A,a,(a.norm_at s u).trans ?_,SliceNorm.of_unit ?_⟩
  · rw [e]
    exact ((fieldLine J K x).norm_starProjection_apply_le _).trans
      ((M.le_opNorm _).trans_eq (by rw [u,mul_one]))
  intro y m n
  obtain ⟨B,b,l,i⟩ := g.at_unit (field_free s m) n
  have k := g.across s p dim (field_free s f) u (field_free s m) n a e b l
  rw [norm_sub_rev] at k
  have t := (B-A).le_opNorm y
  rw [n,mul_one] at t
  rw [← sub_add_sub_cancel M B A,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add i (t.trans k)).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
