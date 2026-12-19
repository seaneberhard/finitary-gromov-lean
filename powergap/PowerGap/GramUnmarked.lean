/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBulk

/-! The generating function for arbitrary subsets is close to its constant term. -/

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

def ordinaryCost (H : ℕ) (β d j : ℝ) := 4096*H*j*β^2 + 64*H*d⁻¹*β*j

theorem ordinary [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β) :
    weight β (surplus (values q T)) ≤
      ordinaryCost H β (finrank ℝ E) (Fintype.card I) * weight β (values q T) +
      weight β (dust (I := I) H) := by
  have a := weight_le p (bulk s pos g norm err)
  rw [weight_add,weight_add,weight_mul,weight_mul] at a
  have y := weight_double p (basic_fee b s pos q T ord)
  have z := weight_faces p q T
  refine a.trans (add_le_add
    ((add_le_add (mul_le_mul_of_nonneg_left y (by positivity))
      (mul_le_mul_of_nonneg_left z (by positivity))).trans ?_) le_rfl)
  unfold ordinaryCost
  exact le_of_eq (by ring)

theorem center_cost {x a c e : ℝ} (p : 0 ≤ c) (z : c ≤ 1/2) (h : e ≤ 1/2)
    (y : a ≤ 1) (u : x - a ≤ c*x + e) :
    x ≤ 3 ∧ x - a ≤ 3*c + e := by
  have w : x ≤ 3 := by
    by_contra! m
    linarith only [u,y,h,m,mul_le_mul_of_nonneg_right z (by linarith only [m] : 0 ≤ x)]
  exact ⟨w,by linarith only [u,mul_le_mul_of_nonneg_left w p]⟩

theorem ordinary_small [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β)
    (small : ordinaryCost H β (finrank ℝ E) (Fintype.card I) ≤ 1/2)
    (tiny : weight β (dust (I := I) H) ≤ 1/2) :
    weight β (values q T) ≤ 3 ∧ weight β (surplus (values q T)) ≤
      3*ordinaryCost H β (finrank ℝ E) (Fintype.card I) + weight β (dust (I := I) H) := by
  have a := ordinary s pos g norm err ord p
  rw [weight_surplus] at a ⊢
  exact center_cost (by unfold ordinaryCost; positivity) small tiny (cut_small q ∅ norm) a

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
