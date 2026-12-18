/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockReframe
public import PowerGap.PositiveSum

/-! Identify the purity of a cut with the quadratic form of the lifted covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem tile_total (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F)
    (v : X → E) : ∑ y, ‖tile e b v y‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [tile,pack_norm]
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),Fintype.sum_prod_type,sum_comm]

omit [Fintype X] in
theorem tile_purity (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F)
    (v : X → E) : purity e v = ‖raw (tile e b v)‖^2 := by
  rw [purity,Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,part,raw,sum_inner,inner_sum,pairs,join,
    inner_tmul,tile,pack_inner,sum_mul_sum]
  exact swap_sums (fun a c z y =>
    ⟪v (e.symm (a,y)),v (e.symm (a,z))⟫ * ⟪v (e.symm (c,y)),v (e.symm (c,z))⟫)

theorem block_purity (h : Cooperates s e) (v : (I → D) → E) :
    purity e v = ⟪block v s (WithLp.toLp 2 v),WithLp.toLp 2 v⟫ := by
  let b := EuclideanSpace.basisFun U ℝ
  rw [block_form h b,tile_purity e b,← real_inner_self_eq_norm_sq,raw_inner]

omit [Fintype X] in
theorem block_family (S : X → Finset I) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    PosFamily (fun i => block v (S i)) 1 := by
  intro i
  let b := EuclideanSpace.basisFun (↥(S i) → D) ℝ
  have h := split_cooperates (D := D) (S i)
  exact ⟨block_symm h b v,block_positive h b v,
    block_square h b (raw_small _ ((tile_total _ _ _).le.trans norm))⟩

theorem one_family (b : OrthonormalBasis D ℝ E)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ) :
    PosFamily (fun i => block v {i}) θ := by
  intro i
  have h := single_cooperates (D := D) i
  exact ⟨block_symm h b v,block_positive h b v,block_square h b (cap i)⟩

end Sketch
end BGT.Gap.Power.Rotations
