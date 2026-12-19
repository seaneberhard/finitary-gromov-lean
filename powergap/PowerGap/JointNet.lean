/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointScales
public import PowerGap.JointCut
public import PowerGap.FiberCells

/-! A short trace tail pays for both the fine exceptional directions and the coarse centralizer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c : Finset (Rot E)}

theorem Design.one_fiber (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^87390)
    (sub : a ⊆ (relatives s₀ R)^orbitLength t q j) (sep : Apart a (resolution t j))
    (tail : ShortTail (t^(powerLength t (finrank ℝ E))) J W) (main : SparseAd t e W H)
    (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ intermediate t j) :
    a.card ≤ 2^(finrank ℝ E*t^227000) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300000 := Nat.cast_le.mpr p.dim
  obtain ⟨_,_,w,_⟩ := digit_relative big scale.hi (dR_nonneg E) ed
  obtain ⟨sm,fit⟩ := joint_room big step (dR_nonneg E) ed
  obtain ⟨T,sz,cut⟩ := tail.joint_cut big K d.rank
  obtain ⟨y,inside,ap,card⟩ := fiber_cells p.units sep
    (pow_pos (by omega : 0 < t) (powerLength t (finrank ℝ E))) (inv_pos.mpr (tower_pos t 87462)) (fine_fit big) fit
    (inv_nonneg.mpr (tower_pos _ _).le) sm w (inv_nonneg.mpr (tower_pos _ _).le)
    (fun A u B v ne near => d.local_pairs scale p step (sub u) (sub v)
      (sep A u B v ne) near) cut (two_steps big j (finrank ℝ E)) orbit
  have v := main.cell big (coarse_pos t e j) (coarse_fit big scale.hi j)
    ((inter_room big j (finrank ℝ E)).trans (le_max_left _ _)) ap U (fun _ u => orbit _ (inside u))
  refine (card.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (joint_price big sz)) v)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (fiber_loss big scale.lo scale.hi scale.lower)

end Sketch
end BGT.Gap.Power.Rotations
