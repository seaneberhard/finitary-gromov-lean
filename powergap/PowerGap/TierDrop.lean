/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyDrop
public import PowerGap.TierReturn

/-! Remove a low rank contribution using a smaller order of flat exclusion. -/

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

theorem tier_drop {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 1164960)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ τ) :
    ∃ W, l * ‖L.starProjection W‖ ≤ 1/20 ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-L.starProjection T-W)‖ ≤ (tower t 1164840)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 1164960 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,cap,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^1899996).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := tier_return b c big prev ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨W,wide.return_bound rank.le lp (Lᗮ.orthogonalProjectionOnto T).prop zn rfl rfl,
    wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 1164840).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations
