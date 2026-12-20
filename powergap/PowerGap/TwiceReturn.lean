/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwiceInserts
public import PowerGap.TierInduction

/-! A second output cut costs only the small projection of the previously flattened tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
    (cost : 4*(1+8*(finrank ℝ E:ℝ)^4)*ε ≤ blockTrack t i h*tower t 1164959) :
    ‖W‖ ≤ 2/3 := by
  let B := 1+8*(finrank ℝ E:ℝ)^4
  let X := Lᗮ.starProjection W
  have xn : ‖X‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans
    (hw.symm ▸ (first_contract Pᗮ Z).trans norm)
  have xf : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 1164960 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 1164959 ≤ 1164960))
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
end BGT.Gap.Power.Rotations
