/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSidePrice

/-! The trace deficit of the selected projection is negligible relative to dimension. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}


theorem Screen.rank (v : Screen Q P μ)
    (big : 120000000 ≤ t) (low : t^53999000 < finrank ℝ E)
    (rk : finrank ℝ Q ≤ t^53935000) :
    finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  refine (Nat.mul_le_mul_right _ (v.rk.trans (Nat.mul_le_mul (by omega : 4 ≤ t) rk))).trans ?_
  rw [← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right tp (by decide)).trans low.le

theorem screen_trace (v : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E) :
    (dR E-realTr P.starProjection)*(t:ℝ)^50000 ≤ dR E := by
  have h : realTr Pᗮ.starProjection ≤ dR Pᗮ := by
    simpa only [dR,tilted,inv_one,map_one,one_mul,mul_one] using trace_tilt Pᗮ 1
  rw [axis_orthogonal_op,map_sub,realTr_one] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^50000)).trans ?_
  unfold dR
  exact_mod_cast v

end Front
end BGT.Gap.Power.Rotations
