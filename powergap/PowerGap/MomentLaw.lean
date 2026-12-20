/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DesignCost
public import PowerGap.PathTransfer

/-! An approximation to left invariance on all products of boundedly many real matrix coefficients, by a single finitely supported distribution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

def testProd {I : Type} [Fintype I] (z w : I → E) (U : Rot E) :=
  ∏ j, ⟪U (z j),w j⟫

def MomentLaw (law : Law E) (t : ℕ) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) :=
  ∀ V, Admissible Q J K V → ∀ {I : Type} [Fintype I], Fintype.card I ≤ momentOrder t (finrank ℝ E) →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ (tower t 1164810)⁻¹

section
variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

theorem testProd_mean (z w : I → E) (law : Law E) (V : Rot E) :
    law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U)) =
      ⟪law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z)),mono b c w⟫ := by
  rw [inner_sub_left,Law.mean_inner]
  have eq : liftRot b c V (law.mean (productAt b c z)) =
      law.mean (fun U => productAt b c z (V*U)) := by
    unfold Law.mean productAt
    simp only [map_sum,map_smul,lift_pure]
    rfl
  rw [eq,Law.mean_inner]
  simp only [productAt,mono_inner,testProd]
  rfl

theorem testProd_displace {z : I → E} (w : I → E) (n : ∀ j, ‖w j‖ ≤ 1) {δ : ℝ}
    (bound : ‖law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z))‖ ≤ δ) :
    |law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U))| ≤ δ := by
  rw [testProd_mean b c]
  refine (inner_estimate _ ?_).trans bound
  rw [mono_norm]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => n i)).trans_eq (by simp)
end

variable [Finite A] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

theorem design_from_comparison (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (test : law.Compares (relatives s U) (blockTrack t i h)
      (blockTrack t i h*tower t 1164940) (blockTrack t i h*tower t 1164940)) :
    MomentLaw law t Q J K := by
  classical
  intro V v I _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (I → D)
  obtain ⟨Q',r',c',fixed⟩ := stable_cover a
  obtain ⟨b,z,wz⟩ := CutGram.align (forbidden J K Q')
  have prep : Prepared b a := ⟨Q',z,r',wz,c',fixed⟩
  let c : OrthonormalBasis (I → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply path_invariance b a prep captures c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  have p := track_positive big i h
  refine (productAt_fixed b c n hW (mul_nonneg p.le (tower_pos _ _).le) p.le test).trans ?_
  refine design_move big i h (design_small big a.index a.stage) rfl ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact design_precision big a.dim (ord.trans (moment_order_le big _)) i h

theorem short_design (a : Ready big i h s U J K) :
    ∃ (Q : Submodule ℝ E) (law : Law E) (q : ℕ), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      law.Short (relatives s U) q ∧ q ≤ 2^(t^1899963) ∧
      q*blockTrack t i h ≤ (tower t 1164925)⁻¹ ∧ MomentLaw law t Q J K ∧
      Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 1164975) := by
  obtain ⟨Q,rk,cap,fixed⟩ := stable_cover a
  have p := track_positive big i h
  have ep := mul_pos p (tower_pos t 1164940)
  obtain ⟨j,low,high⟩ := integral_step ep (design_small big a.index a.stage)
  have fee := design_length big a.dim i h high
  obtain ⟨ν,short,test⟩ := short_law (a := 0) (l := t^1899963)
    (relatives s U) ep p (track_box big i h) low le_rfl
  rw [pow_zero,inv_one,mul_one] at test
  exact ⟨Q,ν,_,rk,short,fee.2,fee.1,design_from_comparison a cap test,fixed⟩

end Sketch
end BGT.Gap.Power.Rotations
