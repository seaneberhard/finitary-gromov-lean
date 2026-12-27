/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalCross

/-! A maximum displacement direction and its behavior under conjugation. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


def PeakMotion (X : Rot E) (v : E) :=
  ‖v‖ = 1 ∧ ∀ y : E, ⟪offset X v,offset X y⟫ = ‖offset X‖^2*⟪v,y⟫

theorem peak_motion (X : Rot E) (h : 0 < finrank ℝ E) : ∃ v, PeakMotion X v := by
  obtain ⟨b,a,d,p⟩ := gram_diagonal (Y:=offset X)
  obtain ⟨i,_,g⟩ := exists_max_image univ a ⟨⟨0,h⟩,mem_univ _⟩
  have l : a i = ‖offset X‖^2 := by
    rw [← norm_gram]
    exact le_antisymm ((le_abs_self _).trans (d.eval_le _))
      (diagonal_bound b b _ a d.eval (p i) fun j => ⟨p j,g j (mem_univ _)⟩)
  refine ⟨b i,b.orthonormal.norm_eq_one i,?_⟩
  intro y
  rw [← adjoint_inner_left]
  change ⟪(adjoint (offset X)*offset X) (b i),y⟫ = _
  rw [d.eval,l,real_inner_smul_left]

omit [FiniteDimensional ℝ E]

theorem PeakMotion.attain (h : PeakMotion X v) : ‖offset X v‖ = ‖offset X‖ := by
  have d := h.2 v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.1,one_pow,mul_one] at d
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp d

theorem offset_back (Y X : Rot E) (v : E) :
    Y (offset (Y⁻¹*X*Y) v) = offset X (Y v) := by
  change Y (Y.symm (X (Y v))-v) = X (Y v)-Y v
  rw [map_sub,Y.apply_symm_apply]

theorem PeakMotion.back (h : PeakMotion X v) (Y : Rot E) :
    PeakMotion (Y⁻¹*X*Y) (Y.symm v) := by
  refine ⟨(Y.symm.norm_map _).trans h.1,fun y => ?_⟩
  rw [← Y.inner_map_map,offset_back,offset_back,Y.apply_symm_apply,h.2,shifted_size,
    ← Y.inner_map_map (Y.symm v) y,Y.apply_symm_apply]

end Front
end BGT.Gap.Power.Rotations
