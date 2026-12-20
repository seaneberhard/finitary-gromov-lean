/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMetric

/-! Restrict products to a family of invariant spaces. Values away from the subgroup are irrelevant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

structure Actions (H : Subgroup (Rot E)) (P : ∀ i, Rot E → Rot (F' i)) : Prop where
  unit (i : J) : P i 1 = 1
  mul (i : J) {U V : Rot E} (u : U ∈ H) (v : V ∈ H) : P i (U*V) = P i U * P i V

theorem Actions.inv (act : Actions H P) (i : J) (u : U ∈ H) : P i U⁻¹ = (P i U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← act.mul i (H.inv_mem u) u,inv_mul_cancel,act.unit]

theorem Actions.bracket (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i ⁅U,V⁆ = ⁅P i U,P i V⁆ := by
  rw [commutatorElement_def,commutatorElement_def,
    act.mul i (H.mul_mem (H.mul_mem u v) (H.inv_mem u)) (H.inv_mem v),
    act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u,act.inv i v]

theorem Actions.conj (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i (U*V*U⁻¹) = P i U*P i V*(P i U)⁻¹ := by
  rw [act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u]

end Sketch
end BGT.Gap.Power.Rotations
