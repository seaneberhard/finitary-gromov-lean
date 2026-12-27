/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandTotal

/-! Sum the dimension estimate and express it through the trace deficit. -/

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


theorem band_pay_total [DecidableEq ι] (π₀ : ι → κ) (m : ℕ) (a : ∀ i, wt i ≤ 1) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*((Fintype.card ι:ℝ)-∑ i, wt i) + ∑ b ∈ bandIds π₀, bandMass π₀ wt b^2 := by
  rw [band_loss_sum,← band_card_sum π₀,← band_mass_sum π₀,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  simpa only [Nat.cast_lt] using band_pay (m:=m) (show bandMass π₀ wt b ≤ ((bandSet π₀ b).card:ℝ) by
    unfold bandMass
    exact (sum_le_sum fun i _ => a i).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one]))

theorem band_pay_trace [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    (π₀ : ι → κ) (P : Submodule ℝ E) (m : ℕ) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*(dR E-realTr P.starProjection) +
        ∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b^2 := by
  have a := band_pay_total π₀ m (fun i => (cos_weight_unit e P i).2)
  rw [cos_weight_sum,← finrank_eq_card_basis e.toBasis] at a
  exact a

end Front
end BGT.Gap.Power.Rotations
