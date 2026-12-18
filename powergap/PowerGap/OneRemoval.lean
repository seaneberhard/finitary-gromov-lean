/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ReturnSmall

/-! One contraction step for a stable space with the required spreading and harmonicity properties. -/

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

set_option exponentiation.threshold 1200000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 600001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem removal_factor {n : ℕ} (big : 600001 ≤ t) (dim : n ≤ t^300000) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (n:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (strong_dim big dim 4 (by decide)) _
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem removal_limit (big : 600001 ≤ t) (st : h ≤ 2) (i : ℕ) :
    scalarTrack t i h*tower t 90226 ≤ (strong big).τ i-4*scalarTrack t i h := by
  let B := tower t 90376
  have a := (stage_δ big i).le.trans (track_base big i h)
  have p : 1 ≤ B := tower_one _ _
  have e : 20*B^6*scalarTrack t i h ≤ (strong big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 90376 (by decide)))
      (stage_δ big i).le (stage_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine (mul_le_mul_of_nonneg_right ?_ a).trans e
  have k : tower t 90226 ≤ B := tower_mono big (by decide)
  linarith only [k,one_le_pow₀ p (n := 6),le_self_pow₀ p (by decide : 6 ≠ 0)]

theorem one_removal (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^89696)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 44858) (t^129100))
    (captures : Captures (relatives s U) _root_.id (t^129100)
      (scalarTrack t i h*tower t 90226) (tower t 89806)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ scalarTrack t i h*tower t 90226) :
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b c s U H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ (tower t 89806)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ scalarTrack t i h*tower t 90226 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^264248).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := return_small b c a ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨L.starProjection T,W,(L.orthogonalProjectionOnto T).prop,
    (L.norm_starProjection_apply_le T).trans norm,stable.project b c fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 89806).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations
