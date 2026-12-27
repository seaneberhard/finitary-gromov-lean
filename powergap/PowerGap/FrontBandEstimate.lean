/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandSquare

/-! A projected power-trace test for the mass of large spectral bands. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}


theorem band_square_trace (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E)
    (pl : 0 < l)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)*(∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b ^ 2) ≤
      8*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 := by
  have a := (band_square_cost π₀ (fun i => (cos_weight_unit e P i).1)
    _ (fun i j => cos_kernel_pos h i j l)
    (fun i j z => cos_kernel_near h i j (within i j z))).trans (cos_energy h P l)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<l by exact_mod_cast pl)
  linarith only [a]

theorem band_trace_square (P : Submodule ℝ E) (X : Rot E)
    (p : 0 < dR E) (l : ℕ) :
    ∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 =
      dR E^2 * ∑ n ∈ range l, tau (P.starProjection * op (X^n))^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [tau_eq,← mul_pow,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

theorem band_loss_bound [DecidableEq ι] (h : Diagonal e (cosOp X) c₁)
    (p : 0 < dR E) (pl : 0 < l) (pm : 0 < m)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss π₀ m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have r := band_pay_trace e π₀ P m
  have s := band_square_trace h P pl within
  rw [band_trace_square P X p] at s
  have t : (0:ℝ) < (l:ℝ)*m := by positivity
  apply le_of_mul_le_mul_left _ t
  linarith only [s,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left high t.le,mul_le_mul_of_nonneg_left power p.le]

end Front
end BGT.Gap.Power.Rotations
