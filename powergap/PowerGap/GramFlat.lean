/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCutoff
public import PowerGap.ProjectionCapture

/-! Exclusion of flat harmonic tensors via weighted reduced matrices and repeated signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1200000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 600001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

def Prepared (b : OrthonormalBasis D ℝ E) (_a : Ready big i h s U J K) : Prop :=
  ∃ (Q : Submodule ℝ E) (q : Finset D), finrank ℝ Q ≤ t^199100 ∧
    Aligned b q (forbidden J K Q) ∧ Captures (relatives s U) _root_.id (t^199100)
      (scalarTrack t i h*tower t 114150) (tower t 114030)⁻¹ Q

theorem gram_flat (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      scalarTrack t i h*tower t 114149 < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 114149 := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  have tp : 0 < t := by omega
  have dp := (by positivity : 0 < t^215398).trans_le a.rank
  have : Nonempty D := Fintype.card_pos_iff.mp
    (dp.trans_eq (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨Q,q,rQ,good,cQ⟩ := prep
  obtain ⟨f',tag⟩ := some_tag q
  have rg := ranges big a.rank
  have d := Nat.pow_log_le_self t dp.ne'
  obtain ⟨u,near,en⟩ := tagged_lists c a rg d ord rQ good cQ m.le f harm tag
  have large (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 114150 :=
    (f V hV).trans (mul_le_mul_of_nonneg_left (tower_mono big (by decide))
      ((stage_δ big i).le.trans (track_base big i h)))
  let B := forbidden J K Q
  have rank := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ rQ)
  let w := taggedRows f' u
  have y := sampled_fitted (Y := adjustedSample B w v) a m flat
    ⟨F,inferInstance,inferInstance,inferInstance,c,fun V hV => ⟨liftRot b c V,large V hV⟩⟩
    (by rw [adjustedSample,add_sub_cancel_left]; exact near)
  obtain ⟨P,r,cut⟩ := tilt_discard (m := 511) big (adjusted_symmetric B w v) y
  obtain ⟨W,rw,cw⟩ := adjusted_cut P B w v cut
  have small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled w v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹ :=
    ⟨W,(Nat.mul_le_mul_right _ rw).trans (discard_rank big a.rank r rank),cw⟩
  obtain ⟨k,rk,cost⟩ := tagged_price a b (ord.trans (moment_order_le big _))
    rg.samples (wide_fee big ord) tag (space_size big q (good.count.trans rank))
    (fun V hV => tracked b c v V (large V hV)) u en small
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations
