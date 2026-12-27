/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandLarge

/-! The ambient wave is the dimension-weighted average of its band waves. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}


omit [FiniteDimensional ℝ E] in
theorem wave_sum (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    wave N m ρ Y i = 1+∑ n ∈ range m, tau (op (Y^(n+1)))*(radial N ρ i ^ (n+1)).re := by
  simp [wave,signal_form,Complex.re_sum,coeff]

variable [Nontrivial E]

theorem band_average (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i =
      dR E*wave N m ρ Y i := by
  have f : ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b) = dR E := by
    simp only [size_band,band_card_sum,Fintype.card_fin]
    rfl
  simp_rw [wave_sum,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,f,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  congr 1
  calc
    _ = ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^(n+1))) :=
      sum_congr rfl (fun _ v => (band_moment v _).symm)
    _ = _ := by rw [band_trace_total,tau_eq,← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end Front
end BGT.Gap.Power.Rotations
