/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPair

/-! The operator metric is the maximum of the two diagonal distances. -/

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
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}

theorem pair_bound {U X : Rot P} {V Y : Rot Pᗮ}
    (h : ‖op U - op X‖ ≤ ρ) (k : ‖op V - op Y‖ ≤ ρ) :
    ‖op (pair P U V) - op (pair P X Y)‖ ≤ ρ := by
  have b := (norm_nonneg _).trans h
  apply ContinuousLinearMap.opNorm_le_bound _ b
  intro z
  let v := P.orthogonalProjectionOnto z
  let w := Pᗮ.orthogonalProjectionOnto z
  have e : (v:E)+w = z := starProjection_add_starProjection_orthogonal (K:=P) z
  change ‖pair P U V z - pair P X Y z‖ ≤ _
  rw [← e,pair_apply,pair_apply]
  exact sum_near b (component_near h v) (component_near k w)

theorem pair_sides {U X : Rot P} {V Y : Rot Pᗮ}
    (h : ‖op (pair P U V) - op (pair P X Y)‖ ≤ ρ) :
    ‖op U - op X‖ ≤ ρ ∧ ‖op V - op Y‖ ≤ ρ := by
  have b := (norm_nonneg _).trans h
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ b
    intro v
    have r := component_near h ((v:E)+(0:Pᗮ))
    rw [pair_apply,pair_apply,map_zero,map_zero,Submodule.coe_zero,add_zero,add_zero,
      add_zero,← Submodule.coe_sub,norm_coe,norm_coe] at r
    exact r
  apply ContinuousLinearMap.opNorm_le_bound _ b
  intro w
  have r := component_near h (((0:P):E)+w)
  rw [pair_apply,pair_apply,map_zero,map_zero,Submodule.coe_zero,zero_add,zero_add,
    zero_add,← Submodule.coe_sub,norm_coe,norm_coe] at r
  exact r

end Front
end BGT.Gap.Power.Rotations
