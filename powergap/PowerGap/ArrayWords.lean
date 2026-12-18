/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionStep

/-! Track all probe tests along a word and its inverse before using right translates of the marking. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V W : Rot E} {δ ε : ℝ}
  {v : (I → D) → E} {b : OrthonormalBasis D ℝ E}

theorem TracksTest.product (a : TracksTest b v V ε) (d : TracksTest b v W δ) :
    TracksTest b v (V*W) (ε+δ) := by
  intro z nz
  have h (i) : ‖W (z i)‖ ≤ Fintype.card D := (W.norm_map _).le.trans (nz i)
  let w := fun i => W (z i)
  change ‖V (W (test b v z))-test b v (fun i => V (W (z i)))‖ ≤ _
  rw [add_mul,add_comm (ε*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (test b v w)) _).trans
    (add_le_add ?_ (a w h))
  rw [← map_sub,V.norm_map]
  exact d z nz

theorem TracksTest.inverse (a : TracksTest b v V ε) : TracksTest b v V⁻¹ ε := by
  intro z nz
  have h (i) : ‖V.symm (z i)‖ ≤ Fintype.card D := (V.symm.norm_map _).le.trans (nz i)
  have y := a (fun i => V.symm (z i)) h
  simp only [LinearIsometryEquiv.apply_symm_apply] at y
  rw [← V.norm_map,map_sub,norm_sub_rev]
  change ‖V (test b v (fun i => V.symm (z i)))-V (V.symm (test b v z))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {q : ℕ}

theorem test_power (a : ∀ U ∈ S, TracksTest b v U ε) (w : W ∈ S^q) :
    TracksTest b v W (q*ε) := by
  induction q generalizing W with
  | zero =>
    rw [pow_zero] at w
    have h : W = 1 := mem_singleton.mp w
    subst W
    intro z _
    simp
  | succ q ih =>
    rw [pow_succ'] at w
    obtain ⟨U,hu,Y,hy,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (a U hu).product (ih hy)

theorem test_shift (a : ∀ U ∈ S, TracksTest b v U ε) (y : V ∈ S) (w : W ∈ S^q) :
    TracksTest b v (W⁻¹*V*W) ((2*(q:ℝ)+1)*ε) := by
  have d := test_power a w
  rw [show (2*(q:ℝ)+1)*ε = q*ε+ε+q*ε by ring]
  exact (d.inverse.product (a _ y)).product d

end Sketch
end BGT.Gap.Power.Rotations
