/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierLists
public import PowerGap.TierCutoff
public import PowerGap.GramFlat

/-! The induction step excludes a flat harmonic tensor at the next order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

theorem tier_step {N : ℕ} (a : Ready big i h s U J K) (prep : Prepared b a)
    (tier : Tier b a (N/2) ε) (ok : N ≤ powerLength t (finrank ℝ E)+20)
    (ord : Fintype.card I ≤ t^N)
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      ε < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  have tp : 0 < t := by omega
  have dp := (by positivity : 0 < t^1899996).trans_le a.rank
  have : Nonempty D := Fintype.card_pos_iff.mp
    (dp.trans_eq (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨Q,q,rQ,good,cQ,stable⟩ := prep
  obtain ⟨f',tag⟩ := some_tag q
  have rg := tier_ranges big a.rank ok
  have d := Nat.pow_log_le_self t dp.ne'
  obtain ⟨u,near,en⟩ := tier_lists c a tier rg d ord rQ good cQ m.le flat f harm tag
  have large (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ blockTrack t i h*tower t 1164960 :=
    (f V hV).trans ((le_mul_of_one_le_left tier.pos (tower_one t _)).trans tier.cap)
  have ord' : Fintype.card I ≤ momentOrder t (finrank ℝ E) :=
    ord.trans (Nat.pow_le_pow_right tp ok)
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
  obtain ⟨k,rk,cost⟩ := tagged_price a b (ord'.trans (moment_order_le big _))
    rg.samples (wide_fee big ord') tag good.right (stable_square big a.rank rank) stable
    (fun V hV => tracked b c v V (large V hV)) u en small
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations
