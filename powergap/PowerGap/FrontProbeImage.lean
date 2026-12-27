/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeOutput

/-! The image of any well-conditioned restriction provides a common recovery projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


def Visible (t : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∃ G : Submodule ℝ E, finrank ℝ Gᗮ*t^2 ≤ finrank ℝ E ∧
    ∀ x ∈ G, ‖x‖ ≤ tower (t^20) 3 * ‖W x‖

omit [DecidableEq (Rot E)] in
theorem Visible.image (v : Visible t W) :
    ∃ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E ∧
      ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^20) 3 * ‖x‖ := by
  obtain ⟨G,n,g⟩ := v
  let L := G.map W.toLinearMap
  let f : G →ₗ[ℝ] L := LinearMap.codRestrict L (W.toLinearMap.comp G.subtype)
    (fun x => ⟨x,x.property,rfl⟩)
  have inj : Function.Injective f := by
    intro x y e
    have a : W (x:E) = W (y:E) := congrArg Subtype.val e
    have b := g ((x:E)-(y:E)) (G.sub_mem x.property y.property)
    rw [map_sub,a,sub_self,norm_zero,mul_zero] at b
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp b))
  have r : finrank ℝ G ≤ finrank ℝ L := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨Lᗮ,(Nat.mul_le_mul_right _ ?_).trans n,?_⟩
  · have := L.finrank_add_finrank_orthogonal
    have := G.finrank_add_finrank_orthogonal
    omega
  rw [orthogonal_orthogonal]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,rfl,g _ hy⟩

omit [DecidableEq (Rot E)] in
theorem image_record (h : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ ε*‖x‖)
    (a : ‖M*W‖ ≤ δ) (p : 0 ≤ δ) (e : δ*ε ≤ σ) (s : 0 ≤ σ) :
    ‖M*Pᗮ.starProjection‖ ≤ σ := by
  refine opNorm_le_bound _ s (fun x => ?_)
  obtain ⟨y,g,b⟩ := h _ (proj_mem Pᗮ x)
  change ‖M (Pᗮ.starProjection x)‖ ≤ _
  rw [← g]
  exact ((M*W).le_opNorm y).trans ((mul_le_mul a b (norm_nonneg _) p).trans
    (by rw [← mul_assoc]; exact mul_le_mul e (Pᗮ.norm_starProjection_apply_le x) (norm_nonneg _) s))

end Front
end BGT.Gap.Power.Rotations
