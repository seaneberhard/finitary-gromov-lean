/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMeshRate

/-! A union estimate over the two image meshes without absolute-value signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}


def mesh_test (M : E →L[ℝ] E) (B : I → Rot E) (U : Rot E) (w₀ : I → ℝ)
    (j : I × (E × E)) : ℝ :=
  w₀ j.1 * exp (dR E/10000*⟪adjoint M j.2.1,U (B j.1 (M j.2.2))⟫)

theorem mesh_lower (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (B : I → Rot E) (X : Rot E) :
    (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) * exp (50*dR E/10^9) ≤
      ∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), mesh_test M B X w₀ j := by
  have nn (i : I) (h : i ∈ s) (j : E × E) : 0 ≤ mesh_test M B X w₀ (i,j) :=
    mul_nonneg (w _ h) (exp_pos _).le
  rw [Finset.sum_product,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => 1/1000 < ‖M * op (X*B i) * M‖) s)
    fun i hi _ => sum_nonneg fun j _ => nn i hi j)
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h⟩ := mem_filter.mp hi
  obtain ⟨x,hx,y,hy,d⟩ := mesh_witness p u v h
  refine le_trans ?_ (single_le_sum (f:=fun j => mesh_test M B X w₀ (i,j))
    (fun j _ => nn i a j) (show (x,y) ∈ C₁ ×ˢ C₂ from mem_product.mpr ⟨hx,hy⟩))
  apply mul_le_mul_of_nonneg_left _ (w _ a)
  apply exp_le_exp.mpr
  change _ ≤ dR E/10000 * ⟪adjoint M x,(X*B i) (M y)⟫
  have e : 0 ≤ dR E := by unfold dR; positivity
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left d.le
    (by positivity : 0 ≤ dR E/10000))

theorem mesh_sum (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∑ i ∈ s, w₀ i = 1) :
    (∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), w₀ j.1) * exp (22*dR E/10^9) ≤ exp (24*dR E/10^9) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum,w,mul_one,card_product,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul u.size v.size (by positivity)
    (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

end Front
end BGT.Gap.Power.Rotations
