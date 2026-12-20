/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierMain
public import PowerGap.TierTarget
public import PowerGap.SteadyScalar
public import PowerGap.GramIndexed

/-! Variance of the sampled covariance with a variable order of tests. -/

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

variable [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
  {v : (I → D) → E} {f : D → WalshBits D → Bool}

theorem tier_variance (a : Ready big n h l U J K)
    {u : ℕ} {ε : ℝ} (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (ord : Fintype.card I ≤ t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives l U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (tag : GoodTag q f) :
    (univ.expect fun u : I → Table (Fin (t^m)) D =>
      ‖sampled (taggedRows f u) ((forbidden J K Q)ᗮ.starProjection ∘ v) -
        raw ((forbidden J K Q)ᗮ.starProjection ∘ v)‖^2) ≤
        (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E) / 2 := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  have w := screened_variance (Fin (t^m)) tag ((forbidden J K Q)ᗮ.starProjection ∘ v)
  rw [Fintype.card_fin] at w
  have p : 0 ≤ 2/power t m := div_nonneg (by norm_num) (power_pos big _).le
  refine w.trans ((option_sum b v p good).trans ?_)
  have count : Fintype.card (Option I) ≤ 2*t^L := by
    rw [Fintype.card_option]
    have := Nat.one_le_pow L t tp
    omega
  have y := tier_purity a tier rg dim count rank good captures
    ((scalar_energy b v).le.trans norm) (gate_flat b v _ (by exact (pow_pos tp k).trans_le dim) flat)
    (scalar_harmonic b v harm)
    (fun V hv => scalar_motion b v c V _ (fix V hv))
  exact variance_target big ((power_pos big _).trans_le (Nat.cast_le.mpr dim)) y

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
