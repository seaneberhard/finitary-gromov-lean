/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceCorner

/-! Factoring the projected trace with a multiplicative dimension loss. -/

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

omit [DecidableEq (Rot E)]


theorem trace_factor [Nontrivial E] (s : ScalarList J K) (l : LineScalar J K N)
    (c : P.starProjection*N=N*P.starProjection)
    (dim : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E) (tp : 0 < t)
    (sym : adjoint M=M) (h : ‖M‖ ≤ 1) (u : ‖N‖ ≤ 1) (v : ‖A₀‖ ≤ 1)
    (w : ‖(A₀-N)*P.starProjection‖ ≤ ε) :
    |tau (P.starProjection*M*A₀)-tau (P.starProjection*M)*tau A₀| ≤
      2*ε+2*((t:ℝ)^50000)⁻¹*|tau (P.starProjection*M)| := by
  let a := tau (P.starProjection*M)
  have b : |a| ≤ 1 :=
    (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans P.starProjection_norm_le))
  have d : |tau A₀-tau N| ≤ ε+((t:ℝ)^50000)⁻¹*2 := by
    rw [← map_sub]
    exact (trace_near dim tp w).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add v u).trans_eq (by norm_num))) (by positivity)))
  have e : |tau (P.starProjection*M*A₀)-a*tau N| ≤ ε := by
    rw [show a*tau N=tau (P.starProjection*M*N) from (l.product_trace s c sym (proj_adj P)).symm,
      ← map_sub,← mul_sub,tau_comm,← mul_assoc]
    exact (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans w))
  have g : 0 ≤ ε := (norm_nonneg _).trans w
  have z : |a*tau N-a*tau A₀| ≤ ε + ((t:ℝ)^50000)⁻¹*2*|a| := by
    rw [← mul_sub,abs_mul,abs_sub_comm,mul_comm |a|]
    refine (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right g b) le_rfl
  refine (abs_sub_le _ (a*tau N) _).trans ((add_le_add e z).trans ?_)
  change _ ≤ 2*ε+2*((t:ℝ)^50000)⁻¹*|a|
  exact le_of_eq (by ring)

theorem projection_lower [Nontrivial E] (dim : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E)
    (tp : 0 < t) : 1-((t:ℝ)^50000)⁻¹ ≤ tau P.starProjection := by
  have a := corner_error dim tp (1 : E →L[ℝ] E)
  rw [one_mul,axis_orthogonal_op,map_sub,tau_one,norm_one,mul_one] at a
  linarith only [(abs_le.mp a).2]

end Front
end BGT.Gap.Power.Rotations
