/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlPrice

/-! The scalar algebra commutes with both of the projections. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


omit [DecidableEq (Rot E)] in
theorem field_project (s : ScalarList J K) (f : forbidden J K Q = Q)
    (l : LineScalar J K N) :
    Q.starProjection*N=N*Q.starProjection := by
  ext x
  change Q.starProjection (N x) = N (Q.starProjection x)
  have h := Q.starProjection_apply_mem x
  have g : N (Qᗮ.starProjection x) ∈ Qᗮ :=
    (field_free (Q:=Q) s (by rw [f];exact Qᗮ.starProjection_apply_mem x)) (l.line _)
  have e : N x = N (Q.starProjection x)+N (Qᗮ.starProjection x) := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [e,map_add,starProjection_eq_self_iff.mpr (in_field_space f h l),
    (Q.starProjection_apply_eq_zero_iff).mpr g,add_zero]

theorem Shield.central (v : Shield (relatives s B) t n q Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (l : LineScalar J K N) :
    P.starProjection*N=N*P.starProjection := by
  obtain ⟨μ,u,w⟩ := v.lift
  apply u.reduce
  rw [Law.mean,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := w i hi
  have j := word_inv (relatives_inv s B) h
  have k := field_project z.units m.field l
  rw [smul_mul_assoc,mul_smul_comm,tilted,mul_assoc,
    ← l.comm (word_central z.left j) (word_central z.right j),
    ← mul_assoc,mul_assoc (op i.2) Q.starProjection,k,← mul_assoc,
    ← l.comm (word_central z.left h) (word_central z.right h),mul_assoc N,mul_assoc N]

end Front
end BGT.Gap.Power.Rotations
