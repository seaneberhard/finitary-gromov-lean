/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SevenBalance
public import PowerGap.FifthProduct

/-! Estimate a product of seven operators on a common approximate eigenvector. -/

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

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem product_close {b : ℝ} (cp : 0 ≤ c) (bp : 0 ≤ b) (bc : b ≤ c)
    (h : ∀ i, ‖A i‖ ≤ c) (one : ∀ i, ‖A i x - b • x‖ ≤ c/10^9)
    (l : List I) :
    ‖(l.map A).prod x - b^l.length • x‖ ≤ l.length * c^l.length / 10^9 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,List.length_cons]
    exact fifth_step cp bp bc (h i) (one i) ih

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem seven_operator (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (h : ∀ i, ‖A i‖ ≤ c) (one : ∀ i, ‖A i x - ((1/7:ℝ)*c) • x‖ ≤ c/10^9)
    (l : List I) (len : l.length = 7) :
    c^7 ≤ 10^8*‖(l.map A).prod‖ := by
  have r := product_close cp (show 0 ≤ (1/7:ℝ)*c by positivity)
    (by linarith only [cp]) h one l
  rw [len] at r
  have v := (norm_le_norm_sub_add (((1/7:ℝ)*c)^7 • x) ((l.map A).prod x)).trans
    (add_le_add (by rw [norm_sub_rev]) ((l.map A).prod.le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/7:ℝ)*c)^7),n] at v
  norm_num at v r
  linarith only [v,r,pow_nonneg cp 7]

end Sketch
end BGT.Gap.Power.Rotations
