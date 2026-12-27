/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridStart

/-! An explicit estimate for the exceptional mass charged to the field projection. -/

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


theorem arc_bill (g : ProbeSpace t) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1) (N : ℕ) :
    (t:ℝ)^20*(144*arcDebit (t^2) N ε) ≤ N := by
  have a : (921600000000:ℝ) ≤ t := by exact_mod_cast (le_trans (by decide) g.large : 921600000000 ≤ t)
  have b : (↑(t^2:ℕ):ℝ)+1 ≤ 2*(t:ℝ)^2 := by
    rw [Nat.cast_pow]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ t by linarith only [a]) (n := 2)]
  have r : (144*4*2*100000000:ℝ)*(t:ℝ)^20*((↑(t^2:ℕ):ℝ)+1)^3 ≤ (t:ℝ)^27 := by
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3)
      (show (0:ℝ) ≤ (144*4*2*100000000:ℝ)*(t:ℝ)^20 by positivity)
    refine u.trans ?_
    linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ (t:ℝ)^26 by positivity)]
  rw [arcDebit,firstRate,tol]
  linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right r p).trans e)
    (Nat.cast_nonneg (α := ℝ) N)]

theorem arc_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E) (s : ScalarList J K)
    (x : Commute J (op X)) (u : Commute J (op U)) (a : TwoTraces J X)
    (b : ‖R‖ ≤ 1) (f : Thin (1-R) ε) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1)
    (v : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (op X) (adjoint (op X)) U)
    (w : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (adjoint (op X)) (op X) U⁻¹)
    (z : η ≤ tol) :
    LightAt ⁅X,U⁆ t k := by
  have i : ‖adjoint (op X)‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  have y := commute_adj x (scalar_skew (scalar_cases s).1)
  exact grid_light g h₀ l s u a (arc_bill g p e _)
    (orders_cost (wave_room (by omega)) b f p s (norm_op _) i x y u v w z)

end Front
end BGT.Gap.Power.Rotations
