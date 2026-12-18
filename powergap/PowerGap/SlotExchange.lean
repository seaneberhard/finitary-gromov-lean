/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Purity
public import PowerGap.MultiCut

/-! Exchange the coordinates of two tensor indices. Changes on disjoint sets of slots commute. -/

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

abbrev Rows (X E : Type) [NormedAddCommGroup E] := PiLp 2 (fun _ : X => E)

def exchange (s : Finset I) (x y : I → D) (i : I) : D :=
  if i ∈ s then y i else x i

omit [Fintype D] [Fintype I] in
theorem exchange_same (s : Finset I) (x : I → D) : exchange s x x = x := by
  funext i; simp [exchange]

omit [Fintype D] [Fintype I] in
theorem exchange_outside {s t : Finset I} (h : Disjoint s t) (x y z : I → D) :
    exchange s x (exchange t y z) = exchange s x y := by
  funext i
  by_cases g : i ∈ s
  · simp [exchange,g,disjoint_left.mp h g]
  simp [exchange,g]

omit [Fintype D] [Fintype I] in
theorem exchange_comm {s t : Finset I} (h : Disjoint s t) (x y z : I → D) :
    exchange t (exchange s x y) z = exchange s (exchange t x z) y := by
  funext i
  by_cases g : i ∈ s
  · simp [exchange,g,disjoint_left.mp h g]
  simp [exchange,g]

def Cooperates (s : Finset I) (e : (I → D) ≃ U × V) : Prop :=
  ∀ x y, exchange s x y = e.symm ((e y).1,(e x).2)

omit [Fintype I] [Fintype D] in
theorem split_cooperates (s : Finset I) : Cooperates s (splitSet s D) := by
  intro x y
  apply (splitSet s D).injective
  rw [Equiv.apply_symm_apply]
  ext i
  · change exchange s x y i = y i
    exact ite_eq_left i.property
  · change exchange s x y i = x i
    exact ite_eq_right i.property

omit [Fintype I] [Fintype D] in
theorem single_cooperates (i : I) : Cooperates {i} (splitAt i D) := by
  intro x y
  apply (splitAt i D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change exchange {i} x y i = y i
    exact ite_eq_left (mem_singleton_self _)
  · funext j
    change exchange {i} x y j = x j
    exact ite_eq_right (fun h => j.property (mem_singleton.mp h))

omit [Fintype I] [Fintype D] [Fintype U] [Fintype V] in
theorem Cooperates.apply {s : Finset I} {e : (I → D) ≃ U × V} (h : Cooperates s e)
    (a b : U) (c d : V) : exchange s (e.symm (a,c)) (e.symm (b,d)) = e.symm (b,c) := by
  rw [h _ _,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Sketch
end BGT.Gap.Power.Rotations
