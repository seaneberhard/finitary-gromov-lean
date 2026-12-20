/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArrayWords
public import PowerGap.RetentionBudget

/-! Use the original marking to record the signed rows after applying the chosen rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

omit [DecidableEq I] in
theorem freeze_right [Nonempty D] (ne : s.Nonempty) (U : L → Rot E) (W : Rot E)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (l : ℕ) (ρ : ℝ) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*(Fintype.card (I × M)*finrank ℝ E))*price r U ρ ∧
      ∀ a ∈ r, ∀ c ∈ r, ∀ i j, ‖((U a*W)⁻¹*(U c*W)) (probe b (u i) j)-probe b (u i) j‖ ≤
        ((2:ℝ)^l)⁻¹ := by
  let f := Fintype.equivFin (I × M)
  let v := fun p : I × M => probe b (u p.1) p.2
  obtain ⟨r,sub,good,keep,k⟩ := fix_tuple ne U (fun x => W (v (f.symm x)))
    (fun x => (W.norm_map _).le.trans (probe_norm _ _ _)) l ρ
  refine ⟨r,sub,good,keep,fun a ha c hc i j => ?_⟩
  have e := k c hc a ha (f (i,j))
  rw [f.symm_apply_apply] at e
  rw [← (U a*W).norm_map,map_sub]
  change ‖(U a*W) ((U a*W).symm ((U c*W) (v (i,j))))-(U a*W) (v (i,j))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

end Sketch
end BGT.Gap.Power.Rotations
