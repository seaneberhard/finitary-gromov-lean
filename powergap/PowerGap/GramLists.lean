/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramVariance
public import PowerGap.JointEnergy

/-! One choice of tagged lists suffices simultaneously for variance and padding. -/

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

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}
theorem tagged_lists (a : Ready big n h l U J K)
    (rg : Range L m k) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^199100)
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^199100)
      (scalarTrack t n h*tower t 114150) (tower t 114030)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t n h*tower t 114149)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    ∃ u : I → Table (Fin (t^m)) D,
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2 ≤
        (power t 300520)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy (taggedRows f u) v ≤
        4*Fintype.card (I → Fin (t^m) × (WalshBits D → Bool)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have e := tagged_variance c a rg dim ord rank good captures norm fix harm tag
  have d := dim.trans_eq (Module.finrank_eq_card_basis b.toBasis)
  have en := walsh_pad_bound (Fin (t^m)) tag norm (pad_target big ord rg d)
  have dp := (power_pos big _).trans_le (Nat.cast_le.mpr dim : power t k ≤ (finrank ℝ E:ℝ))
  have p := mul_pos (inv_pos.mpr (power_pos big 300520)) (div_pos (power_pos big 300000) dp)
  obtain ⟨u,x,y⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) v) e en
  exact ⟨u,x.trans_eq (mul_div_cancel₀ _ (by norm_num)),y.trans_eq (by ring)⟩
end CutGram

end Sketch
end BGT.Gap.Power.Rotations
