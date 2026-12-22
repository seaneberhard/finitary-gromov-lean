/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGramCutoff
public import PowerGap.IntervalGramOptionTrace
public import PowerGap.IntervalRankUpgrade
public import PowerGap.IntervalRemovalBudget
public import PowerGap.IntervalSlotTest
public import PowerGap.IntervalTwiceInserts
public import PowerGap.IntervalWalshFreeze
public import PowerGap.PilotPrelude

/-! Every step in the induction on the order exponent stays within the sampling budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

variable {N : ℕ}

theorem tier_ranges (big : 6000001 ≤ t) (y : t^2579996 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    TierRange N (listOrder t d) (Nat.log t d) (N/2) (splitSize t d) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have a := powerLength_hi t d
  have b : powerLength t d ≤ max 3400 (Nat.log t d - 2577199) := by
    unfold powerLength
    omega
  unfold listOrder
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  generalize powerLength t d = L at a b ok ⊢
  generalize splitSize t d = r at lo s₁ s₂ ⊢
  generalize Nat.log t d = e at h s₁ s₂ b ⊢
  constructor <;> omega

theorem tier_room (big : 6000001 ≤ t) (y : t^2579996 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    t^((splitSize t d)+N/2+50) ≤ d := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have p := (pow_pos (by omega : 0 < t) _).trans_le y
  refine (Nat.pow_le_pow_right (by omega : 0 < t) ?_).trans (Nat.pow_log_le_self t p.ne')
  unfold powerLength at ok
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A captured exceptional space in a basis adapted to the scalar operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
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

def Prepared (b : OrthonormalBasis D ℝ E) (_a : Ready big i h s U J K) : Prop :=
  ∃ (Q : Submodule ℝ E) (q : Finset D), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
    Aligned b q (forbidden J K Q) ∧ Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q ∧
      Fixed (relatives s U) _root_.id (forbidden J K Q).starProjection (blockTrack t i h*tower t 318975)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The induction step excludes a flat harmonic tensor at the next order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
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
  have dp := (by positivity : 0 < t^2579996).trans_le a.rank
  have : Nonempty D := Fintype.card_pos_iff.mp
    (dp.trans_eq (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨Q,q,rQ,good,cQ,stable⟩ := prep
  obtain ⟨f',tag⟩ := some_tag q
  have rg := tier_ranges big a.rank ok
  have d := Nat.pow_log_le_self t dp.ne'
  obtain ⟨u,near,en⟩ := tier_lists c a tier rg d ord rQ good cQ m.le flat f harm tag
  have large (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ blockTrack t i h*tower t 318960 :=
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Iterate the order increase. At exponent N the previous test exponent is at most N/2+1. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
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

theorem tier_induction (a : Ready big i h s U J K) (prep : Prepared b a)
    {N : ℕ} (ok : N ≤ powerLength t (finrank ℝ E)+20) (p : 0 ≤ ε)
    (cost : (tower t 225000)^N*ε ≤ blockTrack t i h*tower t 318960) :
    Reject b s U J K (t^N) ε := by
  have w := tower_one t 225000
  have tp : 0 < t := by omega
  induction N using Nat.strong_induction_on generalizing ε with
  | ind N ih =>
    intro I F _ _ _ _ _ c ord T norm flat harm
    by_cases lo : N ≤ 65
    · obtain ⟨V,hV,z⟩ := no_flat b c a (ord.trans
        (Nat.pow_le_pow_right tp (by omega))) norm flat harm
      exact ⟨V,hV,lt_of_le_of_lt ((le_mul_of_one_le_left p (one_le_pow₀ w)).trans cost) z⟩
    have small : N/2+1 < N := by omega
    have cap : (tower t 225000)^(N/2+1)*(tower t 225000*ε) ≤ blockTrack t i h*tower t 318960 := by
      rw [← mul_assoc,← pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w small) p).trans cost
    have v := mul_nonneg (zero_le_one.trans w) p
    have prev : Reject b s U J K (t^(N/2+1)) (tower t 225000*ε) :=
      ih _ small (small.le.trans ok) v cap
    have lim := powerLength_hi t (finrank ℝ E)
    have tier : Tier b a (N/2) ε :=
      ⟨by omega,by omega,tier_room big a.rank ok,p,
        (le_mul_of_one_le_left v (one_le_pow₀ w)).trans cap,prev⟩
    exact tier_step b c a prep tier ok ord norm flat harm

theorem tier_flat (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      blockTrack t i h*tower t 318959 < 2*‖T-rotateFirst b c V T‖ := by
  have m := powerLength_hi t (finrank ℝ E)
  have p := (block_δ big i).le.trans (block_base big i h)
  have cost : (tower t 225000)^(powerLength t (finrank ℝ E)+20)*
      (blockTrack t i h*tower t 318959) ≤ blockTrack t i h*tower t 318960 := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p
    have cap : (tower t 225000)^(powerLength t (finrank ℝ E)+20) ≤ tower t 318959 :=
      tower_raise big (by decide) (by omega)
    exact (mul_le_mul_of_nonneg_right cap (tower_pos t _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  exact tier_induction b a prep le_rfl (mul_nonneg p (tower_pos _ _).le) cost c ord norm flat harm

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A second output cut costs only the small projection of the previously flattened tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


theorem twice_return (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    {m : ℝ} (spread : TwiceSpread L l m (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (p : 0 ≤ ε)
    (cost : 4*(1+8*(finrank ℝ E:ℝ)^4)*ε ≤ blockTrack t i h*tower t 318959) :
    ‖W‖ ≤ 2/3 := by
  let B := 1+8*(finrank ℝ E:ℝ)^4
  let X := Lᗮ.starProjection W
  have xn : ‖X‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans
    (hw.symm ▸ (first_contract Pᗮ Z).trans norm)
  have xf : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 318960 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 318959 ≤ 318960))
      ((block_δ big i).le.trans (block_base big i h)))
    linarith only [cost,p,mul_nonneg (by positivity : 0 ≤ (finrank ℝ E:ℝ)^4) p]
  have room := capture_dim big a.rank
  have pos : 0 < finrank ℝ E := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  obtain ⟨Q,bound,_,low,motion⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    xn (rigid_rel a) pos (by omega) xf (ok.trans (removal_limit big a.stage i))
  obtain ⟨small,cut⟩ := spread.initial rank hz norm hw flat bound.le
  let Y := firstOp Qᗮ.starProjection X
  obtain ⟨d₁,d₂,fn⟩ := spread.final_projection bound.le
    (Lᗮ.starProjection_apply_mem W) cut rfl low
  have yf : InPlace b c s U Y (B*ε) := motion
  let R := Lᗮ.starProjection Y
  have rf : InPlace b c s U R (B*ε) := (stable.orth b c).project b c yf
  refine twice_restore L Q (Z := X) (T := Y) rfl rfl small d₁ d₂ ?_
  change ‖R‖ ≤ 3/5
  by_contra! high
  have g : 0 < ‖R‖ := by linarith
  have harm := kill _ (Lᗮ.smul_mem (‖R‖⁻¹) (show R ∈ Lᗮ from Lᗮ.starProjection_apply_mem Y))
  obtain ⟨V,hV,bad⟩ := tier_flat b c a prep ord
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg g.le,inv_mul_cancel₀ g.ne'])
    (renorm_flat high fn) harm
  rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg g.le,
    mul_left_comm,lt_inv_mul_iff₀ g] at bad
  have k := rf V hV
  have n := ((norm_nonneg _).trans k)
  change 4*B*ε ≤ _ at cost
  nlinarith only [k,n,bad,high,cost]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! One contraction step for a stable space with the required spreading and harmonicity properties. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem one_removal (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 318959) :
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b c s U H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ (tower t 318840)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 318960 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 318959 ≤ 318960))
      ((block_δ big i).le.trans (block_base big i h)))
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^2579996).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have v : InPlace b c s U W ((1+8*(finrank ℝ E:ℝ)^4)*ε) := wf
  have fee := mul_le_mul_of_nonneg_right (twice_budget big a.dim) p
  have wn : ‖W‖ ≤ 2/3 := twice_return b c a prep ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat v (by positivity)
    (by linarith only [fee,cost])
  refine ⟨L.starProjection T,W,(L.orthogonalProjectionOnto T).prop,
    (L.norm_starProjection_apply_le T).trans norm,stable.project b c fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 318840).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Iterate the contraction and control the absolute error and the fixation cost separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem first_scalar (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem repeat_removal (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 318959) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*(tower t 318840)⁻¹ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)))
  | succ q ih =>
    let B := tower t 5
    have bigB : 3 ≤ B := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have dp := inv_nonneg.mpr (tower_pos t 318840).le
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := one_removal b c a prep ord stable kill spread captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L.add_mem h (L.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B^q*(B*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

theorem removal_total (big : 6000001 ≤ t) :
    (tower t 5)^(2*t^318840) ≤ tower t 318846 := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    (pow_succ' t (5+318840)).symm.le)

theorem removal_rem (t : ℕ) : (2/3:ℝ)^(2*t^318840) ≤ (tower t 318840)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem approximation (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 318846 * ε ≤ blockTrack t i h*tower t 318959) :
    ∃ H ∈ L, ‖H‖ ≤ 3 ∧ InPlace b c s U H (tower t 318846*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 4*(tower t 318840)⁻¹ := by
  have f := mul_le_mul_of_nonneg_right (removal_total big) p
  obtain ⟨H,m,n,u,w⟩ := repeat_removal b c a prep ord stable kill spread captures norm fix p _ (f.trans cost)
  exact ⟨H,m,n,fun V hV => (u V hV).trans f,by linarith only [w,removal_rem t]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Approximate an almost fixed tensor outside the common exceptional subspace by pair insertions of shorter almost fixed tensors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_count (big : 6000001 ≤ t) (ord : Fintype.card I ≤ t^318730)
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 318740 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t 318730 := Nat.cast_le.mpr ord
  refine le_trans ?_ (power_gain big (by decide : 318730 < 318740) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] [DecidableEq (Rot E)] in
theorem unit_wide (big : 6000001 ≤ t) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (J K : E →L[ℝ] E) :
    2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2 := by
  rw [Fintype.card_prod,Nat.cast_mul]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have q : (Fintype.card I:ℝ) ≤ power t (powerLength t (finrank ℝ E)+20) := Nat.cast_le.mpr ord
  rw [spread_degree_sq]
  refine le_trans ?_ (power_gain big (by omega : powerLength t (finrank ℝ E)+20 < powerLength t (finrank ℝ E)+40) (by norm_num : (8:ℝ) ≤ 6000001))
  linarith only [q,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem pair_resolution (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 318960) (tower t 318840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 318846*ε ≤ blockTrack t i h*tower t 318959) :
    ∃ X : Pieces I D J K,
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X)‖ ≤ 4*(tower t 318840)⁻¹ ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*(tower t 318846*ε) := by
  have small := (unit_wide big ord J K).trans (twice_room big a.rank)
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^2579996).trans_le a.rank
  have sp := assembly_twice b c a.units pos small big a.rank (unit_wide big ord J K)
  obtain ⟨H,⟨X,rfl⟩,bound,move,error⟩ := approximation b c a prep ord
    (inserts_stable b c a.left a.right) (fun _ => inserts_orth b c) sp captures norm fix p cost
  refine ⟨X,error,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Projecting in any chosen slot acts dually on that coordinate of every product tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable (Q : Submodule ℝ E)

def projSlot (j : I) (T : F) : F :=
  (focusAt b c j).symm (firstOp Q.starProjection (focusAt b c j T))

omit [FiniteDimensional ℝ F] in
theorem proj_slot_dist (j : I) (T W : F) :
    ‖projSlot b c Q j T - projSlot b c Q j W‖ ≤ ‖T-W‖ := by
  rw [projSlot,projSlot,← map_sub,LinearIsometryEquiv.norm_map,← first_sub,← map_sub]
  exact (first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)

omit [FiniteDimensional ℝ F] in
theorem proj_slot_loss (j : I) (T : F) :
    ‖T-projSlot b c Q j T‖ = ‖firstOp Qᗮ.starProjection (focusAt b c j T)‖ := by
  rw [← (focusAt b c j).norm_map (T - _),map_sub,projSlot,LinearIsometryEquiv.apply_symm_apply,
    first_orth]

theorem first_pure (Q : Submodule ℝ E) (x : E) (w : F) :
    firstOp Q.starProjection (x ⊗ₜ[ℝ] w) = Q.starProjection x ⊗ₜ[ℝ] w := by
  apply mat_injective
  ext y
  rw [first_apply,mat_pure,mat_pure,InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,map_smul]

omit [FiniteDimensional ℝ F] in
theorem proj_slot_test (j : I) (T : F) (z : I → E) :
    ⟪projSlot b c Q j T,mono b c z⟫ =
      ⟪T,mono b c (Function.update z j (Q.starProjection (z j)))⟫ := by
  rw [← (focusAt b c j).inner_map_map (projSlot _ _ _ _ _) _,projSlot,
    LinearIsometryEquiv.apply_symm_apply,first_move,focus_pure,first_pure,
    ← (focusAt b c j).inner_map_map T _,focus_pure,Function.update_self]
  have e : (fun i : {i // i ≠ j} => Function.update z j (Q.starProjection (z j)) i) =
      fun i : {i // i ≠ j} => z i := by
    funext i
    exact Function.update_of_ne i.prop _ _
  rw [e]

omit [FiniteDimensional ℝ F] in
theorem proj_slots (T : F) (s : Finset I) :
    ∃ X : F, ‖T-X‖ ≤ ∑ i ∈ s, ‖firstOp Qᗮ.starProjection (focusAt b c i T)‖ ∧
      ∀ z : I → E, ⟪X,mono b c z⟫ =
        ⟪T,mono b c (fun i => if i ∈ s then Q.starProjection (z i) else z i)⟫ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,by simp,fun _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨Y,d,u⟩ := ih
    refine ⟨projSlot b c Q j Y,?_,fun z => ?_⟩
    · rw [sum_insert hj,← proj_slot_loss]
      exact (norm_sub_le_norm_sub_add_norm_sub T (projSlot b c Q j T) _).trans
        (add_le_add le_rfl ((proj_slot_dist _ _ _ _ _ _).trans d))
    rw [proj_slot_test,u]
    congr 2
    funext i
    by_cases e : i = j
    · subst i; simp [hj]
    simp [e]

variable [DecidableEq D]

theorem telescope_slots (v : ∀ x ∈ Q, V x = x) (T : F) :
    ‖T-liftRot b c V T‖ ≤ ∑ j,
      ‖firstOp Qᗮ.starProjection (focusAt b c j (T-liftRot b c V T))‖ := by
  obtain ⟨X,d,u⟩ := proj_slots b c Q (T-liftRot b c V T) univ
  have e (x : I → D) : ⟪X,c x⟫ = 0 := by
    rw [← mono_basis b c x,u]
    simp only [mem_univ,ite_true]
    let z := fun i => Q.starProjection (b (x i))
    have h : liftRot b c V (mono b c z) = mono b c z := by
      rw [lift_pure]
      exact congrArg (mono b c) (funext fun i => v _ (Q.orthogonalProjectionOnto _).prop)
    change ⟪_ - _,mono b c z⟫ = _
    rw [inner_sub_left]
    have t := (liftRot b c V).inner_map_map T (mono b c z)
    rw [h] at t
    rw [t,sub_self]
  have z : X = 0 := by
    rw [← c.sum_repr' X]
    exact sum_eq_zero fun i _ => by rw [real_inner_comm,e,zero_smul]
  rwa [z,sub_zero] at d

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A rotation fixing the exceptional space can only move the surviving component through the motion of its lower order pieces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable (Q : Submodule ℝ E)

theorem fixed_proj (v : ∀ x ∈ Q, V x = x) :
    Q.starProjection * op V = op V * Q.starProjection := by
  ext x
  change Q.starProjection (V x) = V (Q.starProjection x)
  rw [v _ (show Q.starProjection x ∈ Q from (Q.orthogonalProjectionOnto x).prop)]
  apply eq_starProjection_of_mem_of_inner_eq_zero (Q.orthogonalProjectionOnto x).prop
  intro y hy
  rw [inner_sub_left]
  have k := V.inner_map_map x y
  rw [v y hy] at k
  rw [k,← inner_sub_left]
  exact starProjection_inner_eq_zero _ _ hy

theorem fixed_complement (v : ∀ x ∈ Q, V x = x) (W : Rot F) (T : E ⊗[ℝ] F) :
    firstOp Qᗮ.starProjection (congrIsometry V W T) =
      congrIsometry V W (firstOp Qᗮ.starProjection T) := by
  apply sub_eq_zero.mp
  rw [first_interchange,opposite,fixed_proj Q v,sub_self]
  apply mat_injective
  ext y
  rw [first_apply,map_zero]
  rfl

variable [DecidableEq D]

theorem assembly_motion (j : J*op V = op V*J) (k : K*op V = op V*K)
    (X : Pieces I D J K) {r : ℝ}
    (h : ∀ q, ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ r) :
    ‖assemble b c J K X - rotateFirst b c V (assemble b c J K X)‖ ≤
        (Fintype.card (I × UnitIndex J K):ℝ)*r := by
  rw [assembly_rotate b c j k,← map_sub]
  change ‖∑ q, insertPair b c q.1 (unitTensor J K q.2) ((X-rotatedParts b V X) q)‖ ≤ _
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun q _ => by rw [insert_norm,unit_norm,mul_one]; exact h q

theorem part_motion (v : ∀ x ∈ Q, V x = x) {T H : E ⊗[ℝ] F} {δ r : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ r) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+r := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-H)-g (T-H) + (H-g H) := by rw [map_sub]; abel
  change ‖firstOp Qᗮ.starProjection (T-g T)‖ ≤ _
  rw [eq,first_sum,first_sub]
  have k : firstOp Qᗮ.starProjection (g (T-H)) = g (firstOp Qᗮ.starProjection (T-H)) :=
    fixed_complement Q v _ _
  rw [k,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    ((first_contract _ _).trans h))
  rw [g.norm_map]
  exact add_le_add e e

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Conversion between powers of the tensor error scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i h q n m : ℕ} {ε : ℝ}

theorem tensor_power (big : 6000001 ≤ t) {a b c : ℕ}
    (dim : q ≤ t^b) (le : a+b ≤ c) : (tower t a)^q ≤ tower t c := by
  refine (pow_le_pow_right₀ (tower_one _ _) dim).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) le)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Partial rotations and the cardinality of the remaining slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

structure Admissible (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (V : Rot E) : Prop where
  left : J * op V = op V * J
  right : K * op V = op V * K
  fix : ∀ x ∈ Q, V x = x

theorem tail_card {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Fintype.card {i // i ≠ j} < Fintype.card I := by
  rw [Fintype.card_subtype,← card_univ]
  exact card_lt_card (filter_ssubset.mpr ⟨j,mem_univ _,by simp⟩)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
