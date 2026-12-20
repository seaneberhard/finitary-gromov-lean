/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalMatrix
public import PowerGap.DiagonalRemoval
public import PowerGap.GramTests

/-! A covariance test with one extra pair of slots controls the restricted tensor on every set omitting the marked slot. -/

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

theorem tier_diagonal [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2)
    (S : Finset I) (hi : i ∈ S) (g : S.card ≤ t^u+1) (j : ↥(S.erase i)) :
    pureCut q (S.erase i) (slotGate qᶜ i T) ≤
      8*links b J K (.inl j) (doubled q (S.erase i) (slotGate qᶜ i T)) +
      (Fintype.card D:ℝ)^2*(tower t 582100)⁻¹ := by
  let c := EuclideanSpace.basisFun (S ⊕ S → D) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^(u+1) := by
    have p : 1 ≤ t^u := one_le_pow₀ (by omega)
    have ord : 4*t^u ≤ t^(u+1) := (Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
      (pow_succ' _ _).symm.le
    rw [Fintype.card_sum,Fintype.card_coe]
    omega
  have d : ‖vector c (reduced S T)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives l U) :
      ‖vector c (reduced S T) - liftRot b c V (vector c (reduced S T))‖ ≤
      ε := by
    apply le_of_sq_le_sq _
      tier.pos
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (fix V v)
  have e := (diagonalRows D hi).removal c a tier size (.inl j) rank good captures _ d w
  rw [purity_eq_energy]
  simpa only [vector_at,diagonal_reduced hi,reduced_shadow] using e


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
