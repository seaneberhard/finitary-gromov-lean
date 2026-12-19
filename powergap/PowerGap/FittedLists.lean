/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FittedPurity
public import PowerGap.FittedVariance
public import PowerGap.FittedCost
public import PowerGap.TwinLists

/-! Simultaneous control of the projected covariance error and unprojected padding. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1200000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 600001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


theorem fitted_lists {Q : Submodule ℝ E} {l m u : ℕ} (a : Ready big i h s U J K)
    {v : (I → D) → E} (ord : Fintype.card I ≤ t^l) (room : l+u < m)
    (low : 900 ≤ u)
    (captures : Captures (relatives s U) _root_.id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (budget : (power t (190650-spreadDegree t (finrank ℝ E)))^2 ≤ (finrank ℝ E:ℝ)*power t (u-600))
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives s U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 109189)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    ∃ w : I → Table (Fin (t^m)) D,
      ‖sampled w (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v)‖^2 ≤
        (power t 300520)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy w v ≤ 4*Fintype.card (I → Fin (t^m)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  let d : ℝ := finrank ℝ E
  have dp : 0 < d := (power_pos big _).trans_le (Nat.cast_le.mpr a.rank)
  have mp := power_pos big m
  have up := power_pos big u
  let x := (Fintype.card I:ℝ)*(2/power t m)
  have r : x ≤ (power t u)⁻¹ := twin_fraction big ord room
  have size : (Fintype.card I : ℝ)*(2 / Fintype.card (Fin (t^m))) ≤ 1/2 := by
    rw [Fintype.card_fin]
    refine r.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 600001).trans (power_big big _ (by omega)))
  let w := ((42*10^9)*d+4000*(power t (190650-spreadDegree t (finrank ℝ E)))^2)/d^2
  have bound (S : Finset I) (small : S.card ≤ 335) :
      purity (splitSet S D) (Qᗮ.starProjection ∘ v) ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity : 0 < d^2),mul_comm]
    let f := EuclideanSpace.basisFun (Twin S → D) ℝ
    refine fitted_purity b S v a small captures norm flat harm f
      (fun V hV => (twin_motion b S v c f V norm).trans (fix V hV))
      (twin_headroom big a.dim i h)
  have smaller : ∑ y, ‖(Qᗮ.starProjection ∘ v) y‖^2 ≤ 1 :=
    (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (Qᗮ.norm_starProjection_apply_le (v y)) 2).trans norm
  have q := fitted_variance (Fin (t^m)) smaller (by unfold w; positivity) bound size
  have xp : 0 ≤ x := by unfold x; positivity
  have cost := fitted_cost big low dp (Nat.cast_le.mpr a.dim) budget xp r
  rw [Fintype.card_fin] at q
  let z := (power t 300520)⁻¹ * samplingScale (power t 300000) d
  have zp : 0 < z := mul_pos (inv_pos.mpr (power_pos big _)) (div_pos (power_pos big _) dp)
  have k : 2*(2*x*w+2*x^336) ≤ z := cost
  obtain ⟨y,hy,e⟩ := joint_budget _ _ (half_pos zp) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (show 2*x*w+2*x^336 ≤ z/2 by linarith only [k])) (pad_bound _ norm size)
  exact ⟨y,hy.trans_eq (mul_div_cancel₀ _ (by norm_num)),e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
