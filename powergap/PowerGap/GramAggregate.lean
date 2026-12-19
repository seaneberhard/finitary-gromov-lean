/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramFee

/-! The generating function charges both deletions while paying for only one free position. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

def values (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) := pureCut q S T

theorem values_pos (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) :
    0 ≤ values q T S := cut_nonneg _ _ _

theorem weight_incident {r : ℝ} (p : 0 ≤ β) (h : Fee b J K q T i r) :
    weight β (omitOne i (incident b J K q T i)) ≤ β*(r*weight β (values q T)) := by
  rw [← down_owed,down_weight,← weight_mul β r]
  exact mul_le_mul_of_nonneg_left (weight_le p h) p

theorem weight_double {r : ℝ} (p : 0 ≤ β) (h : ∀ i, Fee b J K q T i r) :
    weight β (down (incident b J K q T)) ≤
      β*((Fintype.card I:ℝ)*(β*(r*weight β (values q T)))) := by
  rw [down_weight]
  apply mul_le_mul_of_nonneg_left _ p
  have w : up (incident b J K q T) = fun S => ∑ i, omitOne i (incident b J K q T i) S := by
    funext S
    have f (i) : omitOne i (incident b J K q T i) S =
        if i ∈ Sᶜ then incident b J K q T i S else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,f,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [w,weight_sum β (fun i => omitOne i (incident b J K q T i))]
  exact (sum_le_sum fun i _ => weight_incident p (h i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

theorem weight_faces (p : 0 ≤ β) (q : Finset D) (T : (I → D) → ℝ) :
    weight β (faces q T) ≤ β*((Fintype.card I:ℝ)*weight β (values q T)) :=
  by
    change weight β (down (fun _ => values q T)) ≤ _
    exact down_const (f := values q T) p (values_pos q T)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
