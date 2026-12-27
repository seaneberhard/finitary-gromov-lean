/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpread

/-! The projection gap uses a single reserved interval of the clock. -/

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


theorem FieldData.spectral_room (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    (finrank ℝ E:ℝ)^2 * ((1/(32*(finrank ℝ E:ℝ)^2))⁻¹*clockAt t η k) ≤
      η*tower t 22840000 := by
  obtain ⟨a,b,_⟩ := z.test_room
  have j := z.big
  have h : 32*(finrank ℝ E:ℝ)^4 ≤ tower t 22830000 := by
    have m : 32 ≤ testScale t := by linarith
    refine (mul_le_mul m (pow_le_pow_left₀ (by positivity) b 4)
      (by positivity) (by linarith)).trans ?_
    rw [← pow_succ']
    exact tower_raise (by omega) (by decide) (by omega)
  have q := (z.later stop).2.1
  rw [clock_add,pow_one] at q
  refine le_trans ?_ q
  rw [one_div,inv_inv]
  linarith only [mul_le_mul_of_nonneg_left h (z.positive k).le]

theorem FieldData.spread_lower (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^53935000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k)) :
    ∃ H : Submodule ℝ E, finrank ℝ Hᗮ < t^53935000 ∧
      ∀ x ∈ H, 1/(32*(finrank ℝ E:ℝ))*‖x‖^2 ≤ ⟪W x,x⟫ := by
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine h.lower (n:=32*finrank ℝ E) c (z.rigid _ keep) fix (by positivity)
    (by positivity) ?_ ?_ (z.spectral_room stop)
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity : (32:ℝ)*finrank ℝ E ≠ 0)).ge
  field_simp
  linarith

end Front
end BGT.Gap.Power.Rotations
