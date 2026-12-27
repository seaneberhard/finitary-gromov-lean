/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPullback

/-! A word supported on a subspace is close to the identity on the orthogonal complement. -/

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
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

variable {P Q : Submodule ℝ F}

theorem Quiet.moves (a : Quiet P U δ) {v : F} (h : v ∈ Pᗮ) :
    ‖U v-v‖ ≤ δ*‖v‖ := by
  obtain ⟨X,x⟩ := a
  have r := component_near x (((0:P):F)+(⟨v,h⟩:Pᗮ))
  rw [pair_apply,map_zero,Submodule.coe_zero,zero_add,zero_add] at r
  exact r

theorem Quiet.columns (a : Quiet P U δ) (h : P ≤ Q) (d : 0 ≤ δ) :
    ‖Rotations.columns Qᗮ U-Rotations.columns Qᗮ 1‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ d
  intro v
  rw [← norm_coe]
  exact a.moves (Submodule.orthogonal_le h v.prop)

theorem Quiet.difference (a : Quiet P U δ) (b : Quiet P V δ) (h : P ≤ Q) (d : 0 ≤ δ) :
    ‖Rotations.columns Qᗮ U-Rotations.columns Qᗮ V‖ ≤ 2*δ := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Rotations.columns Qᗮ 1) _).trans ?_
  rw [norm_sub_rev _ (Rotations.columns Qᗮ V)]
  exact add_le_add (a.columns h d) (b.columns h d)


end Front
end BGT.Gap.Power.Rotations
