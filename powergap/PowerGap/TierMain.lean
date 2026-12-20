/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierTests
public import PowerGap.TierRange

/-! Pay all terms of the projected sum using the previous order of exclusion. -/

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


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

theorem tier_purity [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (count : Fintype.card I ≤ 2*t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : energy T ≤ 1)
    (budget : energy (slotGate qᶜ i T) ≤ 10*qᶜ.card*(finrank ℝ E:ℝ)⁻¹) (harm : HarmAt b J K T i)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    (finrank ℝ E:ℝ)*weight (2/power t m) (surplus (mark i (values q T))) ≤
      10000000*(power t 530)⁻¹ := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp k).trans_le dim
  have small : Fintype.card I ≤ finrank ℝ E := by
    have x := rg.order
    have y := rg.dim
    exact count.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' t L).symm.le.trans ((Nat.pow_le_pow_right tp (by omega : L+1 ≤ k)).trans dim)))
  have g := tier_tests a tier rank good captures norm fix
  have ex := good.count.trans ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank))
  have c := tier_ledger big rg dim count
  obtain ⟨err,low⟩ := tier_dust tier.low tier.bound big a.dim
  have g' := diagonal_tests a tier rank good captures norm i fix
  have e' := diagonal_dust tier.low tier.bound big
    ((Module.finrank_eq_card_basis b.toBasis).symm.le.trans a.dim)
  exact diagonal_close a.units pos g norm err small good harm c
    (inv_anti₀ (power_pos big _) (power_mono big (by decide))) budget g' e' (tier_pay big ex rg dim count) low
    (tier_tail tier.low big a.dim c.base
      (tier_ceiling big (by unfold power; exact_mod_cast count) rg.cutoff))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
