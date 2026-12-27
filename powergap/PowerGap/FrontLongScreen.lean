/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLongPrice

/-! Reading the projected rows at the admissible length. -/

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

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}


variable {u : ℕ} {Q : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem thin_price (g : ProbeSpace t) (b : t^53999000 < finrank ℝ E)
    (f : finrank ℝ Q ≤ t^53935000) : (t:ℝ)^27*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
  have l : 4 ≤ t := le_trans (by decide) g.large
  have d : 0 < dR E := by unfold dR;exact_mod_cast (show 0 < finrank ℝ E by omega)
  rw [← mul_assoc,← div_eq_mul_inv,div_le_one d]
  unfold dR
  exact_mod_cast calc
    t^27*(4*finrank ℝ Q) ≤ t^27*(t^1*t^53935000) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simpa using l) f)
    _ ≤ finrank ℝ E := by
      rw [← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by decide)).trans b.le

theorem long_light [Nontrivial E] (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u)
    (b : t^53999000 < finrank ℝ E) (f : finrank ℝ Q ≤ t^53935000)
    (z : Sketch.Shield Q (units4 J K) R (4*dR Q*(dR E)⁻¹))
    (s : ScalarList J K) (x : Commute J (op X)) (u₁ : Commute J (op U))
    (i : TwoTraces J X) (l : t^13200006 ≤ u^h)
    (w : scaledErrors u h 2 (screen R (units4 J K)) (op X) (adjoint (op X)) U ≤ 1) :
    LightAt ⁅X,U⁆ t 13200000 := by
  have p := a.big
  obtain ⟨c,d⟩ := read_errors a.huge w
  have e : (power u 2)⁻¹ ≤ tol := by unfold tol;linarith only [a.tight]
  exact arc_light g (by omega) ((Nat.pow_le_pow_right (by omega) (by decide)).trans b.le)
    s x u₁ i z.bound z.trace (mul_nonneg (mul_nonneg (by norm_num) (dR_nonneg Q))
      (inv_nonneg.mpr dR_pos.le)) (thin_price g b f)
    (fun _ j v => c.partial (j.trans l) v l)
    (fun _ j v => d.partial (j.trans l) v l) e

end Front
end BGT.Gap.Power.Rotations
