/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairBranch

/-! Motion of the remainder is measured at the same distinguished slot. The number of slots is paid only when the order drops. -/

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

omit [Finite A] [DecidableEq (Rot E)] in
theorem branch_motion {V : Rot E} (v : ∀ x ∈ Q, V x = x) {δ a u : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ a)
    (w : ‖firstOp Qᗮ.starProjection ((3/2:ℝ) • W-rotateFirst b c V ((3/2:ℝ) • W))‖ ≤ u) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+a+2/3*u := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-W-g (T-W)) + (W-g W) := by rw [map_sub]; abel
  rw [show T-rotateFirst b c V T = _ from eq,first_sum]
  have y : T-H-W = T-W-H := by abel
  rw [y] at e
  apply (norm_add_le _ _).trans
  refine add_le_add (part_motion b c Q v e h) ?_
  rw [map_smul,← smul_sub,first_scalar,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)] at w
  unfold g
  linarith only [w]

variable {V : Rot E} {q : ℕ}

theorem branch_estimate (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (v : Admissible Q J K V) (ord : Fintype.card I ≤ q) (size : q ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) (n : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε)
    (p : 0 ≤ ε) (r : ℕ)
    (cost : (tower t 5)^r*ε ≤ blockTrack t i h*tower t 1164959) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*pathLoss t q r := by
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b c V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (path_start _ _ _)))
  | succ r ih =>
    have ep := mul_nonneg (tower_pos t 5).le p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have le := le_mul_of_one_le_left ep (one_le_pow₀ (tower_one t 5) (n := r))
    obtain ⟨X,W,e,m,f,z⟩ := pair_branch b c a prep (ord.trans size) captures n fix p (le.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (tower t 5*ε) := by
      intro R hR
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have step := assembly_motion b c v.left v.right X
      (r := 6*pathLoss t q (r+1)) (fun j => prev.six b _ ((tail_card j.1).le.trans ord)
        _ _ (z j).1 p cost (z j).2)
    exact (branch_motion b c v.fix e step tail).trans (path_pay _ _ _ _)

end Sketch
end BGT.Gap.Power.Rotations
