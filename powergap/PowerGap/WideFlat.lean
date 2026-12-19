/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FittedLists
public import PowerGap.FittedCut
public import PowerGap.ProjectionCapture
public import PowerGap.AdaptiveOrder

/-! A second exclusion of flat harmonic tensors, using small reduced states and the adaptive order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct

set_option exponentiation.threshold 1200000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 600001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

theorem wide_flat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      scalarTrack t i h*tower t 109189 < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 109189 := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  have tp : 0 < t := by omega
  have dp := (by positivity : 0 < t^218898).trans_le a.rank
  have : Nonempty D := Fintype.card_pos_iff.mp
    (dp.trans_eq (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨room,low⟩ := sample_headroom t (finrank ℝ E)
  obtain ⟨Q,rQ,cQ⟩ := common a
  obtain ⟨u,near,en⟩ := fitted_lists b c a ord room (by omega) cQ (sample_gain big a.rank) m.le flat f harm
  have f' (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 109190 :=
    (f V hV).trans (mul_le_mul_of_nonneg_left (tower_mono big (by decide))
      ((stage_δ big i).le.trans (track_base big i h)))
  have small := fitted_cut a rQ m flat
    ⟨F,inferInstance,inferInstance,inferInstance,c,fun V hV => ⟨liftRot b c V,f' V hV⟩⟩ near
  obtain ⟨k,rk,cost⟩ := turned_price a b (ord.trans (moment_order_le big _))
    (by unfold listOrder; omega : listOrder t (finrank ℝ E) ≤ 300000) (wide_fee big ord)
    (fun V hV => tracked b c v V (f' V hV)) u en small
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations
