/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankSum

/-! The additional part of the common projection and its complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


def extra (P C : Submodule ℝ E) := Pᗮ ⊓ C
def mergeSpace (P C : Submodule ℝ E) := P ⊔ extra P C

omit [FiniteDimensional ℝ E] in
theorem extra_le : extra P C ≤ C := inf_le_right

omit [FiniteDimensional ℝ E] in
theorem extra_perp : extra P C ≤ Pᗮ := inf_le_left

theorem extra_split (h : x ∈ (extra P C)ᗮ) :
    ∃ v ∈ P, ∃ y ∈ Cᗮ, v+y=x := by
  have e : (extra P C)ᗮ = P ⊔ Cᗮ := by
    rw [extra,← orthogonal_orthogonal (K:=P ⊔ Cᗮ),← inf_orthogonal,
      orthogonal_orthogonal]
  exact Submodule.mem_sup.mp (e ▸ h)

theorem AlmostIn.extra_rank (a : AlmostIn P C δ) :
    finrank ℝ P + finrank ℝ (extra P C) ≤ finrank ℝ C := by
  refine a.rank_sum ⟨a.pos,a.small,?_,?_⟩ extra_perp
  · intro x hx
    rw [proj_zero (extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)
  · intro x hx
    rw [perp_zero (orthogonal_le extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)

theorem AlmostIn.merge_rank (a : AlmostIn P C δ) :
    finrank ℝ (mergeSpace P C) ≤ finrank ℝ C :=
  (orthogonal_sum extra_perp).le.trans a.extra_rank


end Front
end BGT.Gap.Power.Rotations
