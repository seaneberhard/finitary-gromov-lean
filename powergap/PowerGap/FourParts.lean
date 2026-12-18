/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotExchange

/-! View two overlapping groups of slots in coordinates indexed by their intersection, their two differences, and their common complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

def fourParts (s t : Finset I) (D : Type) :
    (I → D) ≃ (↥(s ∩ t) → D) × (↥(s \ t) → D) × (↥(t \ s) → D) × (↥((s ∪ t)ᶜ) → D) where
  toFun x := (fun i => x i,fun i => x i,fun i => x i,fun i => x i)
  invFun p i := if h : i ∈ s then
      if k : i ∈ t then p.1 ⟨i,mem_inter.mpr ⟨h,k⟩⟩
      else p.2.1 ⟨i,mem_sdiff.mpr ⟨h,k⟩⟩
    else if k : i ∈ t then p.2.2.1 ⟨i,mem_sdiff.mpr ⟨k,h⟩⟩
      else p.2.2.2 ⟨i,mem_compl.mpr (fun u => (mem_union.mp u).elim h k)⟩
  left_inv x := by funext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [h,k]
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      obtain ⟨h,k⟩ := mem_inter.mp i.property
      simp [h,k]
    · funext i
      obtain ⟨h,k⟩ := mem_sdiff.mp i.property
      simp [h,k]
    · funext i
      obtain ⟨h,k⟩ := mem_sdiff.mp i.property
      simp [h,k]
    funext i
    have h := mem_compl.mp i.property
    simp only [mem_union,not_or] at h
    simp [h.1,h.2]

variable {X : Type}

def west (e : X ≃ U × A × B × C) : X ≃ (U × A) × B × C where
  toFun x := (((e x).1,(e x).2.1),(e x).2.2)
  invFun p := e.symm (p.1.1,p.1.2,p.2)
  left_inv x := e.symm_apply_apply _
  right_inv p := by simp

def east (e : X ≃ U × A × B × C) : X ≃ (U × B) × A × C where
  toFun x := (((e x).1,(e x).2.2.1),(e x).2.1,(e x).2.2.2)
  invFun p := e.symm (p.1.1,p.2.1,p.1.2,p.2.2)
  left_inv x := e.symm_apply_apply _
  right_inv p := by simp

end Sketch
end BGT.Gap.Power.Rotations
