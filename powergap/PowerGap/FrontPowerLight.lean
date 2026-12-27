/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerTotal

/-! Passing from the shifted sum to spectral lightness for the new word. -/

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


theorem shifted_total [Nontrivial E] (big : 120000000 ≤ t)
    (a : ∑ j ∈ range l, strength P X (k*(j+1))^2 ≤ (t:ℝ)^5670) :
    ∑ i ∈ range l, tau (P.starProjection*op ((X^k)^i))^2 ≤ (t:ℝ)^6000 := by
  have b : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have c : (1:ℝ) ≤ t := le_trans (by norm_num) b
  have m : (t:ℝ)^5670+1 ≤ (t:ℝ)^6000 := by
    refine le_trans ?_ (pow_le_pow_right₀ c (by decide : 5670+1 ≤ 6000))
    rw [pow_succ _ 5670]
    linarith only [one_le_pow₀ c (n:=5670),mul_le_mul_of_nonneg_left b
      (by positivity : 0 ≤ (t:ℝ)^5670)]
  have y : ∑ i ∈ range (l+1), strength P X (k*i)^2 ≤ (t:ℝ)^6000 := by
    rw [sum_range_succ']
    exact (add_le_add a (pow_le_one₀ (abs_nonneg _) (strength_unit P X _).2)).trans m
  rw [sum_range_succ] at y
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans y)
  simp only [strength,sq_abs,pow_mul,le_refl]

theorem shifted_light [Nontrivial E] (big : 120000000 ≤ t) (s : ProbeSpace t)
    (g : (dR E-realTr P.starProjection)*(t:ℝ)^50000 ≤ dR E)
    (high : t^53999000 < finrank ℝ E) (m : j ≤ 53999000)
    (a : ∑ i ∈ range (t^j), strength P X (k*(i+1))^2 ≤ (t:ℝ)^5670) :
    LightAt (X^k) t j :=
  light_six s (pow_pos (by omega : 0 < t) _)
    ((Nat.pow_le_pow_right (by omega) m).trans high.le) le_rfl
    (light_complement s g) (shifted_total big a)

end Front
end BGT.Gap.Power.Rotations
