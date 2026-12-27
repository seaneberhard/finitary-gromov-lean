/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMeshLower

/-! Exponential tail for one product of allowed local rotations against any probability list. -/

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


theorem ProjectionPath.tail (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (B : I → Rot E) (w : ∀ i ∈ s, 0 ≤ w₀ i) (tot : ∑ i ∈ s, w₀ i = 1) :
    ∃ X, RotationPath D Q J K n X ∧
      (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) ≤ exp (-(dR E/10^8)) := by
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  let ρ := (1/100000:ℝ)/((n:ℝ)+1)
  have e : (n:ℝ)*ρ ≤ 1/100000 := by
    unfold ρ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T,k⟩ := sphere_average sc f dim (by positivity : 0 ≤ dR E/10000)
    (by unfold ρ; positivity : 0 < ρ)
  have q := (adjoint.norm_map _).le.trans p
  obtain ⟨C₁,u⟩ := small_mesh q (by rw [vec_adjoint];exact h)
  obtain ⟨C₂,v⟩ := small_mesh p h
  let L := s ×ˢ (C₁ ×ˢ C₂)
  have a (j : I × E × E) (m : j ∈ L) : ‖j.2.1‖ ≤ 1 :=
    u.unit _ (mem_product.mp (mem_product.mp m).2).1
  have b (j : I × E × E) (m : j ∈ L) : ‖B j.1 (M j.2.2)‖ ≤ 1 :=
    ((B _).norm_map _).le.trans
      (mesh_contract p (v.unit _ (mem_product.mp (mem_product.mp m).2).2))
  have z (j : I × E × E) (m : j ∈ L) : ‖P₀ (adjoint M j.2.1)‖ ≤ 1/100000 :=
    ((P₀*adjoint M).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (a j m)).trans c)
  obtain ⟨X,r,l⟩ := thin_moment path k d half e (s:=L) (f:=fun j => adjoint M j.2.1)
    (g:=fun j => B j.1 (M j.2.2)) (w₀:=fun j => w₀ j.1)
    (fun j m => mesh_contract q (a j m)) b z (fun _ m => w _ (mem_product.mp m).1)
  refine ⟨X,r,le_of_mul_le_mul_right ?_ (exp_pos (50*dR E/10^9))⟩
  refine (mesh_lower p u v w B X).trans (l.trans ((mesh_sum u v tot).trans ?_))
  rw [← exp_add,exp_le_exp]
  linarith only [d]

end Front
end BGT.Gap.Power.Rotations
