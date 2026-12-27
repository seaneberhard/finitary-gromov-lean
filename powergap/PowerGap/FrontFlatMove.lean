/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFlatTrace

/-! Only the original tensor needs a flat marginal. The correction is paid in Hilbert norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}


theorem nearby_spread (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread r (mat (raw y)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass,err,trace_shift f uᶜ x y]

theorem flat_room {d : ℕ} (big : 120000000 ≤ t) (high : t^53999000 < d)
    (p : 0 ≤ a) (flat : (d:ℝ)*a ≤ 100) : (↑(t^53935000:ℕ):ℝ)*a ≤ 1/8 := by
  have h : 800*t^53935000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 800 ≤ t)).trans ((pow_succ' t _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans high.le))
  have l : (800:ℝ)*(↑(t^53935000:ℕ):ℝ) ≤ d := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right l p,flat]

theorem shift_flat (big : 120000000 ≤ t) (high : t^53999000 < finrank ℝ E)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (finrank ℝ E:ℝ)*‖mat (raw x)‖ ≤ 100)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread (t^53935000) (mat (raw y)) :=
  nearby_spread mass (flat_room big high (norm_nonneg _) flat) err

end Front
end BGT.Gap.Power.Rotations
