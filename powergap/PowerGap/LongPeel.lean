/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRotate
public import PowerGap.TwinBound
public import PowerGap.RemovalBudget
public import PowerGap.SafeInserts

/-! Uniform estimates for the first 335 non-distinguished slots of a reduced state. -/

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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


theorem long_peel (a : Ready big i h s U J K) (ord : Fintype.card I ≤ 671)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 1164960) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ t^(splitSize t (finrank ℝ E)) ∧
      ‖firstOp Pᗮ.starProjection T‖ ≤ 2/3 + ‖(inserts b c J K).starProjection T‖ := by
  let L := inserts b c J K
  have stable : BlockStable b c s U L := inserts_stable b c a.left a.right
  have kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X := fun _ => inserts_orth b c
  have Zord : Fintype.card I ≤ t^65 :=
    ord.trans ((show 671 ≤ t by omega).trans (Nat.le_self_pow (by decide) _))
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 1164960 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^1899996).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ 6000 := by
    simp only [Fintype.card_prod,UnitIndex,Fintype.card_fin]
    have m := Nat.mul_le_mul ord (pair_dim J K)
    exact_mod_cast (show 2*(Fintype.card I * finrank ℝ (pairSpace J K)) ≤ 6000 by omega)
  have low : (6000:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    refine (by norm_num : (6000:ℝ)^2 ≤ 6000001^2).trans ?_
    exact_mod_cast (Nat.pow_le_pow_left big 2).trans
      ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 1899996)).trans a.rank)
  have pr : (6000:ℝ) ≤ (power t 920)^2 :=
    (by norm_num : (6000:ℝ) ≤ 6000001).trans
      ((power_big big 920 (by decide)).trans (le_self_pow₀ (power_one big _) (by decide)))
  have spread := assembly_protected b c a.units pos (count.trans low) big a.rank (count.trans pr)
  have wn : ‖W‖ ≤ 2/3 := return_small b c a Zord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨P,rank.le,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  have h₀ := norm_le_norm_sub_add (firstOp Pᗮ.starProjection T)
    (firstOp Pᗮ.starProjection (L.starProjection T))
  rw [← first_sub,eq] at h₀
  exact h₀.trans (add_le_add wn (first_contract _ _))

theorem long_scale (a : Ready big i h s U J K) (ord : Fintype.card I ≤ 671)
    (norm : 0 < ‖T‖) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ ‖T‖ * (blockTrack t i h*tower t 1164960)) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ t^(splitSize t (finrank ℝ E)) ∧
      ‖firstOp Pᗮ.starProjection T‖ ≤ 2/3 * ‖T‖ + ‖(inserts b c J K).starProjection T‖ := by
  have f : InPlace b c s U (‖T‖⁻¹ • T) (‖T‖⁻¹ * ε) := by
    intro V hV
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg norm.le]
    exact mul_le_mul_of_nonneg_left (fix V hV) (by positivity)
  have n : ‖‖T‖⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg norm.le,inv_mul_cancel₀ norm.ne']
  obtain ⟨P,pr,w⟩ := long_peel b c a ord n f (by positivity)
    (by rw [mul_left_comm,inv_mul_le_iff₀ norm]; exact cost)
  refine ⟨P,pr,?_⟩
  have e : firstOp Pᗮ.starProjection (‖T‖⁻¹ • T) = ‖T‖⁻¹ • firstOp Pᗮ.starProjection T := by
    apply mat_injective
    ext x
    simp only [first_apply,map_smul,smul_apply]
  rw [e,map_smul,norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg norm.le,
    inv_mul_le_iff₀ norm,mul_add,← mul_assoc,mul_inv_cancel₀ norm.ne',one_mul,mul_comm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
