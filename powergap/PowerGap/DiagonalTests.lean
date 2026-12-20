/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalErased
public import PowerGap.DiagonalZero

/-! The restricted tensor satisfies every ordinary contraction test although the exceptional projection need not preserve the original tolerance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem diagonal_tests [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (i : I) (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    Tested b J K q (t^u) ((Fintype.card D:ℝ)^2*(tower t 582100)⁻¹) (slotGate qᶜ i T) := by
  intro S hs j
  by_cases z : i ∈ S
  · rw [gate_zero S z]
    have p := tower_pos t 582100
    exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ep _)) (by positivity)
  have w := tier_diagonal a tier rank good captures norm fix (insert i S) (mem_insert_self _ _)
    (by rw [card_insert_of_notMem z]; omega)
  rw [erase_insert z] at w
  exact w j

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
