/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMeshWitness

/-! Explicit exponential rate for a single pair of unit balls. -/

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


omit [FiniteDimensional ℝ E] in
theorem mesh_rate (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (c : ‖P₀ x‖ ≤ 1/100000)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) (e : (n:ℝ)*ρ ≤ 1/100000) :
    (n:ℝ)*(dR E/10000*ρ)+dR E/10000*⟪P₀ x,y⟫+
      (dR E/10000)^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖P₀ x‖^2) ≤ 22*dR E/10^9 := by
  have b : 0 < dR Qᗮ := by linarith only [d,p]
  have h : (dR E/10000)^2/dR Qᗮ ≤ 20*dR E/10^9 := by
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  have q := ((real_inner_le_norm (P₀ x) y).trans
    (mul_le_of_le_one_right (norm_nonneg _) v)).trans c
  have w := mul_le_of_le_one_right (by positivity : 0 ≤ (dR E/10000)^2/dR Qᗮ)
    (show ‖x‖^2-‖P₀ x‖^2 ≤ 1 by
      nlinarith only [u,norm_nonneg x,sq_nonneg ‖P₀ x‖])
  change _ + (dR E/10000)^2/dR Qᗮ*_ ≤ _
  linarith only [w,h,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left q p.le]

theorem thin_moment (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K (dR E/10000) ρ T)
    (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (e : (n:ℝ)*ρ ≤ 1/100000)
    (a : ∀ i ∈ s, ‖f i‖ ≤ 1) (b : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (c : ∀ i ∈ s, ‖P₀ (f i)‖ ≤ 1/100000) (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (dR E/10000*⟪f i,U (g i)⟫)) ≤
      (∑ i ∈ s, w₀ i)*exp (22*dR E/10^9) := by
  obtain ⟨U,r,v⟩ := u.average h a b w
  refine ⟨U,r,v.trans ?_⟩
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mesh_rate p d (c i hi) (a i hi) (b i hi) e)) (w i hi)

end Front
end BGT.Gap.Power.Rotations
