/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramParameters

/-! All weighted orders for a harmonic tensor in the indicated range of sample sizes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1200000

variable {t n h : ℕ} {big : 600001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

theorem weighted_purity [Nonempty D] (a : Ready big n h l U J K)
    (rg : Range L m k) (dim : t^k ≤ finrank ℝ E) (count : Fintype.card I ≤ 2*t^L)
    (rank : finrank ℝ Q ≤ t^199100)
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^199100)
      (scalarTrack t n h*tower t 114150) (tower t 114030)⁻¹ Q)
    (norm : energy T ≤ 1) (harm : HarmAt b J K T i)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (scalarTrack t n h*tower t 114149)^2) :
    (finrank ℝ E:ℝ)*weight (2/power t m) (surplus (mark i (values q T))) ≤
      10000000*(power t 530)⁻¹ := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp k).trans_le dim
  have ord : 2*t^14999 ≤ t^15000 :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans (pow_succ' t 14999).symm.le
  have small : Fintype.card I ≤ finrank ℝ E := by
    have x := rg.order
    have y := rg.dim
    exact count.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' t L).symm.le.trans ((Nat.pow_le_pow_right tp (by omega : L+1 ≤ k)).trans dim)))
  have g := tests a ord rank good captures norm fix
  have ex := good.count.trans ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank))
  have c := ledger big ex rg dim count
  obtain ⟨err,low⟩ := floor_dust big a.dim
  exact close a.units pos g norm err small good harm c low
    (aggregate_tail big a.dim c.base
      (ceiling_cost big (by unfold power; exact_mod_cast count) rg.cutoff))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
