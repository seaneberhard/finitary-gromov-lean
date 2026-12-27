/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridRates

/-! A band condition stated without any cost-plan data. -/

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


def LightAt (X : Rot E) (t k : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → finrank ℝ E*t^10000 ≤ t^k*n →
    ((bandLoss (angleBand X) n).card:ℝ) ≤ 1/10^24*dR E

omit [DecidableEq (Rot E)] in
theorem light_power (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^5000) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^5000 ≤ (t:ℝ)^10000 := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^5000)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by decide)
  have b : dR E*(t:ℝ)^10000 ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

end Front
end BGT.Gap.Power.Rotations
