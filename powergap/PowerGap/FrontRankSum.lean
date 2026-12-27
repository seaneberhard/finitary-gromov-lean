/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontContain

/-! A common capturing space pays for mutually orthogonal nearly invariant projections in full. -/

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


theorem orthogonal_parts (sep : Q ≤ Pᗮ) (hx : x ∈ P ⊔ Q) :
    P.starProjection x + Q.starProjection x = x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,starProjection_eq_self_iff.mpr hu,starProjection_eq_self_iff.mpr hv,
    perp_zero (sep hv),perp_zero (perp_symmetry sep hu),add_zero,zero_add]

theorem orthogonal_sum (sep : Q ≤ Pᗮ) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) = finrank ℝ P + finrank ℝ Q := by
  have e : P ⊓ Q = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left P sep).trans (inf_orthogonal_eq_bot P).le)
  have v := finrank_sup_add_finrank_inf_eq P Q
  rwa [e,finrank_bot,add_zero] at v

theorem AlmostIn.rank_sum (a : AlmostIn P C δ) (b : AlmostIn Q C δ) (sep : Q ≤ Pᗮ) :
    finrank ℝ P + finrank ℝ Q ≤ finrank ℝ C := by
  have e : (P ⊔ Q) ⊓ Cᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot,← norm_le_zero_iff]
    have u := norm_add_le (P.starProjection x) (Q.starProjection x)
    rw [orthogonal_parts sep hx.1] at u
    linarith only [a.outwards _ hx.2,b.outwards _ hx.2,u,
      mul_le_mul_of_nonneg_right a.small (norm_nonneg x)]
  have z := finrank_sup_add_finrank_inf_eq (P ⊔ Q) Cᗮ
  rw [e,finrank_bot,orthogonal_sum sep] at z
  have u := Submodule.finrank_le ((P ⊔ Q) ⊔ Cᗮ)
  have v := C.finrank_add_finrank_orthogonal
  omega


end Front
end BGT.Gap.Power.Rotations
