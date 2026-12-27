/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyStep
public import PowerGap.MeanVariance
public import PowerGap.AscentCost

/-! Uniformly separated sets with at least three words retain variance. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}


theorem level_mean (P : Submodule ℝ E) (A₁ : Finset (Rot E)) : level P A₁ ≤ meanScore A₁ := by
  rw [level,meanScore,lead,frame,frame,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (vec_right_contraction _ P.starProjection_norm_le) (norm_nonneg _)) _

theorem level_gap [Nontrivial E] (big : 120000000 ≤ t)
    (sz : 3 ≤ A₁.card) (far : HSSeparated A₁ (1/10^11)) (P : Submodule ℝ E) :
    invPower t 1000 < 1-level P A₁ := by
  by_contra! u
  have h : (10000000:ℝ) ≤ t := by exact_mod_cast (by omega : 10000000 ≤ t)
  have d : (10:ℝ)^28 ≤ power t 1000 := by
    refine le_trans ?_ (power_mono (by omega) (by decide : 4 ≤ 1000))
    rw [power,Nat.cast_pow]
    exact le_trans (by norm_num : (10:ℝ)^28 ≤ 10000000^4)
      (pow_le_pow_left₀ (by norm_num) h _)
  have b := inv_anti₀ (by norm_num : (0:ℝ) < 10^28) d
  have z : 1-meanScore A₁ ≤ (1/10^11)^2/32 := by
    change invPower t 1000 ≤ _ at b
    linarith only [level_mean P A₁,b,u]
  obtain ⟨C,w,s,k⟩ := half_diameter (card_pos.mp (by omega)) (by norm_num) z
  have e : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro X x Y y
    by_contra ne
    exact (far X (w x) Y (w y) ne).not_ge ((k X x Y y).trans (by norm_num))
  omega

end Front
end BGT.Gap.Power.Rotations
