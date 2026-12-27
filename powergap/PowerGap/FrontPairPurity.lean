/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairSaving

/-! Uniform two-slot purity from the scalar data. One projection serves every eligible harmonic covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}


variable [Finite I]

theorem Selected.pair_purity (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S
      (pairScale t * rankTime t k η i))
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t 31499699)⁻¹ := by
  obtain ⟨big,dim,hi⟩ := pair_room z.big
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b 31499700
  have ap : 0 < pairScale t := by linarith
  have room := (power_mono b (by decide : 31499700 ≤ (53999000:ℕ))).trans
    (show power t 53999000 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨fee,fit,small,le⟩ := pair_budget big
    ((Nat.cast_le.mpr z.dim).trans dim) hi p room time
  have r := d.compress_pair z stop ext cov fix harm supp fee (inv_pos.mpr p)
    (inv_pos.mpr (pow_pos ap 5)) (mul_inv_cancel₀ p.ne').ge fit (by positivity) small
  exact r.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le)
    (by norm_num : (0:ℝ) ≤ 2))).trans (pair_save z.big))


end Front
end BGT.Gap.Power.Rotations
