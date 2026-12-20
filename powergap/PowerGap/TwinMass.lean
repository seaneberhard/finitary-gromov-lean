/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatHarmonic
public import PowerGap.BlockPurity
public import PowerGap.FlatHarmonic
public import PowerGap.FirstMap

/-! A purity is the squared norm of a second, shorter tensor. Projecting its two outside slots gives a bound with two copies of the error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {X A B D E : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def mixedRows (e : X ≃ A × B) (v w : X → E) (a : A × A) :=
  ∑ z : B, v (e.symm (a.1,z)) ⊗ₜ[ℝ] w (e.symm (a.2,z))

def mixedMass (e : X ≃ A × B) (v w : X → E) :=
  ∑ a, ‖mixedRows e v w a‖^2

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem mixedMass_self (e : X ≃ A × B) (v : X → E) :
    mixedMass e v v = purity e v := rfl

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem mixedMass_comm (e : X ≃ A × B) (v w : X → E) :
    mixedMass e v w = mixedMass e w v := by
  refine Fintype.sum_equiv (Equiv.prodComm A A) _ _ fun a => ?_
  simp only [← real_inner_self_eq_norm_sq,mixedRows,sum_inner,inner_sum,inner_tmul,
    Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm]

omit [Fintype X] [Fintype A] in
theorem first_mixed (e : X ≃ A × B) (v w : X → E) (M : E →L[ℝ] E) (a : A × A) :
    mixedRows e (M ∘ v) w a = firstOp M (mixedRows e v w a) := by
  apply mat_injective
  ext x
  rw [first_apply]
  simp [mixedRows,mat_pure,InnerProductSpace.rankOne_apply]

omit [Fintype X] [Fintype A] in
theorem mixedRows_basis (e : X ≃ A × B) (b : OrthonormalBasis D ℝ E)
    (v w : X → E) (a : A × A) (i : D) :
    mat (mixedRows e v w a) (b i) =
      ∑ z, ⟪w (e.symm (a.2,z)),b i⟫ • v (e.symm (a.1,z)) := by
  simp [mixedRows,mat_pure,InnerProductSpace.rankOne_apply]

omit [Fintype X] in
theorem mixedMass_split (e : X ≃ A × B) (v w : X → E) (P : Submodule ℝ E) :
    mixedMass e v w = mixedMass e (P.starProjection ∘ v) w +
      mixedMass e (Pᗮ.starProjection ∘ v) w := by
  let b := stdOrthonormalBasis ℝ E
  rw [mixedMass,mixedMass,mixedMass,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pair_norm b,pair_norm b,pair_norm b,← sum_add_distrib,first_mixed,first_mixed]
  refine sum_congr rfl fun i _ => ?_
  rw [first_apply,first_apply]
  exact norm_sq_eq_add_norm_sq_starProjection _ P

theorem purity_split (e : X ≃ A × B) (v : X → E) (P : Submodule ℝ E) :
    purity e v ≤ 2*mixedMass e (Pᗮ.starProjection ∘ v) v +
      (∑ x, ‖P.starProjection (v x)‖^2)^2 := by
  have s := mixedMass_split e v v P
  have u := mixedMass_split e v (P.starProjection ∘ v) P
  have w := mixedMass_split e v (Pᗮ.starProjection ∘ v) P
  rw [mixedMass_self, mixedMass_comm e _ v] at s
  rw [mixedMass_self, mixedMass_comm e (Pᗮ.starProjection ∘ v) (P.starProjection ∘ v)] at u
  rw [mixedMass_comm e v _] at w
  have p : 0 ≤ mixedMass e (Pᗮ.starProjection ∘ v) (Pᗮ.starProjection ∘ v) :=
    sum_nonneg fun _ _ => sq_nonneg _
  have k := purity_le e (P.starProjection ∘ v)
  simp only [Function.comp_apply] at k
  linarith

end Sketch
end BGT.Gap.Power.Rotations
