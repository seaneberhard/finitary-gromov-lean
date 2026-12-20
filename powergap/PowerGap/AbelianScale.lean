/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNumbers

/-! A single explicit net bound for every precision in the descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {t i k b : ℕ}

theorem abel_cost_bound {η : ℝ} (big : 6000001 ≤ n) (d : finrank ℝ E ≤ n)
    (le : η ≤ invPower n (4*k+31)) (size : n^(k+3) ≤ 2^l) :
    AbelCost E η (invPower n k) (2^(l*finrank ℝ E)) := by
  intro I inst s R ne c
  have p := invPower_pos big (2*k+20)
  have small : invPower n (2*k+20) < 1 := (invPower_tiny big (by omega)).trans_lt (by norm_num)
  have q := invPower_gain big (by omega : k+1 < k+2) (by norm_num : (4:ℝ) ≤ 6000001)
  have h := c.price_aux p.le small (invPower_pos big (4*k+30)).le
    (invPower_pos big (2*k+6)) (invPower_pos big (k+2)) (local_size big size) q
    (local_price_fit big k) (local_price_room big k) d le_rfl
    ((add_le_add_left le _).trans (local_price_reserve big k).1)
  obtain ⟨b,z,g⟩ := shrink_cost (R := R) ne (add_nonneg (invPower_pos big _).le
    (mul_nonneg (by positivity) p.le)) h
  exact ⟨b,z,fun i hi j hj => (g i hi j hj).trans (local_price_reserve big k).2⟩

end Sketch
end BGT.Gap.Power.Rotations
