/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtMotion

/-! Both off-diagonal blocks control the commutator, with no inverse-closure hypothesis. -/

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


theorem AlmostIn.off (a : AlmostIn P C δ) (e : 0 ≤ η)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ (extra P C)ᗮ) : ‖(extra P C).starProjection (X x)‖ ≤ 4*η*‖x‖ := by
  obtain ⟨v,hv,y,hy,z⟩ := extra_split h
  have f := a.decompose hv hy z
  have d : ‖v‖ + ‖y‖ ≤ 4*‖x‖ := by
    linarith only [f,P.norm_starProjection_apply_le x,Cᗮ.norm_starProjection_apply_le x]
  have k := mul_le_mul_of_nonneg_left d e
  have g := (proj_compare (extra_perp (P:=P) (C:=C)) (X v)).trans (proj_motion p₁ hv)
  have i := (proj_compare (extra_le (P:=P) (C:=C)) (X y)).trans (proj_off c₁ hy)
  subst x
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (by linarith only [k,g,i])

theorem two_sides (e : 0 ≤ η)
    (on : ∀ x ∈ P, ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖)
    (off : ∀ x ∈ Pᗮ, ‖P.starProjection (X x)‖ ≤ η*‖x‖) :
    commError P.starProjection X ≤ 2*η := by
  let S := P.starProjection*op X-op X*P.starProjection
  have l (x : E) (h : x ∈ P) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [starProjection_eq_self_iff.mpr h,norm_sub_rev]
    have v := on x h
    rw [starProjection_orthogonal] at v
    exact v
  have r (x : E) (h : x ∈ Pᗮ) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [perp_zero h,map_zero,sub_zero]
    exact off _ h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S x‖ ≤ _
  have u := (l _ (proj_mem P x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) e)
  have v := (r _ (proj_mem Pᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) e)
  have f := (norm_add_le _ _).trans (add_le_add u v)
  rwa [← map_add,starProjection_add_starProjection_orthogonal,← two_mul,← mul_assoc] at f


end Front
end BGT.Gap.Power.Rotations
