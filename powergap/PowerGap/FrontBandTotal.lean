/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpectrumBands

/-! Control the total dimension of the large bands using a weighted sum of squares. -/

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


variable [DecidableEq ι]

theorem band_loss_iff {i : ι} :
    i ∈ bandLoss π₀ m ↔ m < (bandSet π₀ (π₀ i)).card := by
  rw [bandLoss,Finset.mem_filter]
  simp only [mem_univ,true_and,lightIds,Finset.mem_filter,band_point]
  constructor
  · intro h
    exact lt_of_not_ge (fun w => h _ ⟨band_mem π₀ i,w⟩ rfl)
  · rintro h _ ⟨_,l⟩ rfl
    exact h.not_ge l

theorem band_loss_sum (π₀ : ι → κ) (m : ℕ) :
    ((bandLoss π₀ m).card:ℝ) =
      ∑ b ∈ bandIds π₀, if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0 := by
  have e := band_mass_sum π₀ (fun i => if i ∈ bandLoss π₀ m then 1 else 0)
  rw [← sum_filter,show univ.filter (fun i => i ∈ bandLoss π₀ m) = bandLoss π₀ m by ext;simp,
    sum_const,nsmul_eq_mul,mul_one] at e
  rw [← e]
  apply sum_congr rfl
  intro b _
  unfold bandMass
  rw [show (if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0) =
    ∑ _ ∈ bandSet π₀ b, if m < (bandSet π₀ b).card then (1:ℝ) else 0 by
      rw [sum_const,nsmul_eq_mul];split <;>simp]
  apply sum_congr rfl
  intro i h
  simp only [band_loss_iff,(band_point _ _ _).mp h]

theorem band_pay {u r : ℝ} (a : r ≤ u) :
    (m:ℝ)*(if (m:ℝ)<u then u else 0) ≤ 2*m*(u-r)+r^2 := by
  split
  · rename_i h
    nlinarith only [sq_nonneg (r-m),mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) m)]
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a)) (sq_nonneg _)

end Front
end BGT.Gap.Power.Rotations
