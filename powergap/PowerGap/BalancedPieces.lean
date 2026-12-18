/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BisectSigns

/-! Two successive sign choices split a top eigenvector into four nearly equal parts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem balance_half (x y z : E) (p : 0 ≤ δ)
    (d : ‖x-y‖^2 ≤ δ^2) (b : ‖x+y-z‖ ≤ δ) :
    ‖x-(2:ℝ)⁻¹ • z‖ ≤ δ ∧ ‖y-(2:ℝ)⁻¹ • z‖ ≤ δ := by
  have a := le_of_sq_le_sq d p
  have f : (2:ℝ) • (x-(2:ℝ)⁻¹ • z) = x-y+(x+y-z) := by module
  have g : (2:ℝ) • (y-(2:ℝ)⁻¹ • z) = (x+y-z)-(x-y) := by module
  have h := (norm_add_le _ _).trans (add_le_add a b)
  have k := (norm_sub_le _ _).trans (add_le_add b a)
  rw [← f,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [← g,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at k
  constructor <;> linarith only [h,k]

omit [FiniteDimensional ℝ E] in
theorem split_action [DecidableEq I] {s : Finset I} (f : I → E) (p : 0 ≤ δ)
    (fit : ∑ i, ‖f i‖^2 ≤ δ^2) (b : ‖(∑ i ∈ s, f i)-x‖ ≤ δ) :
    ∃ a b : Finset I, Disjoint a b ∧ a ∪ b = s ∧
      ‖(∑ i ∈ a, f i)-(2:ℝ)⁻¹ • x‖ ≤ δ ∧ ‖(∑ i ∈ b, f i)-(2:ℝ)⁻¹ • x‖ ≤ δ := by
  obtain ⟨a,t,d,rfl,v⟩ := bisect_vectors f s
  rw [sum_union d] at b
  exact ⟨a,t,d,rfl,balance_half _ _ _ p
    (v.trans ((sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖f i‖).trans fit)) b⟩

omit [FiniteDimensional ℝ E] in
theorem quarter_action [DecidableEq I] (f : I → E) (p : 0 ≤ δ)
    (fit : ∑ i, ‖f i‖^2 ≤ δ^2) (sum : ∑ i, f i = c • x) :
    ∃ a b d e : Finset I, Disjoint a b ∧ Disjoint a d ∧ Disjoint b d ∧
      Disjoint a e ∧ Disjoint b e ∧ Disjoint d e ∧
      ‖(∑ i ∈ a, f i)-(c/4) • x‖ ≤ δ ∧ ‖(∑ i ∈ b, f i)-(c/4) • x‖ ≤ δ ∧
      ‖(∑ i ∈ d, f i)-(c/4) • x‖ ≤ δ ∧ ‖(∑ i ∈ e, f i)-(c/4) • x‖ ≤ δ := by
  obtain ⟨s,t,v,_,u,w⟩ := split_action (s := univ) (x := c • x) f p fit
    (by rw [sum,sub_self,norm_zero]; exact p)
  obtain ⟨a,b,h,rfl,q,r⟩ := split_action f p fit u
  obtain ⟨d,e,g,rfl,y,z⟩ := split_action f p fit w
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at v
  have k : (2:ℝ)⁻¹ • ((2:ℝ)⁻¹ • (c • x)) = (c/4) • x := by
    rw [smul_smul,smul_smul]; congr 1; ring
  rw [k] at q r y z
  exact ⟨a,b,d,e,h,v.1.1,v.2.1,v.1.2,v.2.2,g,q,r,y,z⟩

end Sketch
end BGT.Gap.Power.Rotations
