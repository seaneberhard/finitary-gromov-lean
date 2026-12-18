/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonBound

/-! Identify a sum over pairs containing a given position and count each pair twice. -/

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

def incident (i : I) : Finset (SlotPair I) := univ.filter fun p => i ∈ p.val

theorem incident_eq (v : (I → D) → E) (i : I) :
    pairList i v = ∑ p ∈ incident i, block v p.val := by
  have pair (j : {a // a ≠ i}) : ({i,j.val} : Finset I) ∈ univ.powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j.val,j.property.symm,rfl⟩⟩
  refine sum_bij (fun j _ => ⟨_,pair j⟩) (fun _ _ => mem_filter.mpr
    ⟨mem_univ _,mem_insert_self _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ eq
    have p : ({i,a.val} : Finset I) = {i,b.val} := congrArg Subtype.val eq
    have u := (mem_insert.mp (p ▸ (show a.val ∈ ({i,a.val} : Finset I) by simp) :
      a.val ∈ ({i,b.val} : Finset I))).resolve_left a.property
    exact Subtype.ext (mem_singleton.mp u)
  intro p h
  have hi := (mem_filter.mp h).2
  have c : (p.val.erase i).card = 1 := by
    rw [card_erase_of_mem hi,(mem_powersetCard.mp p.property).2]
  obtain ⟨j,hj⟩ := card_eq_one.mp c
  have ne : j ≠ i := (mem_erase.mp (hj.symm ▸ mem_singleton_self j : j ∈ p.val.erase i)).1
  exact ⟨⟨j,ne⟩,mem_univ _,Subtype.ext (show ({i,j} : Finset I) = p.val by
    rw [← hj,insert_erase hi])⟩

theorem incident_sum (a : SlotPair I → ℝ) : ∑ i, ∑ p ∈ incident i, a p = 2*∑ p, a p := by
  simp only [incident,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,(mem_powersetCard.mp p.property).2,nsmul_eq_mul]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations
