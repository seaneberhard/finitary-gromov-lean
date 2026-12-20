/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonBudget
public import PowerGap.DesignSteps

/-! Both the individual powers used in the minor and the products used in the common-subspace argument fit in the same ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

variable {h N L : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] [Finite I]
  {s : Finset I} {F : Type} {T : Finset F} {Z : F → Rot E}

theorem Ready.common (p : Ready big i h s R J K)
    (short : ∀ x ∈ T, ∀ y ∈ T, (Z x)⁻¹*Z y ∈ (relatives s R)^L)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) :
    Common t ((relatives s R)^N) J T Z := by
  refine ⟨(relatives s R)^L,short,?_⟩
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro n hn
  have x : W^n ∈ ((relatives s R)^(L*k))^n := pow_mem_pow w
  rw [← pow_mul] at x
  refine pow_subset_pow_right (Ready.has_one p) (le_trans ?_ fits) x
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have v := core_lengths (a := openingPowers t-1) big (by decide : 62 ≤ 1164361)
  rw [Nat.sub_add_cancel (show 1 ≤ openingPowers t from le_trans (by decide : 1 ≤ 2)
    (openingPowers_two big))] at v
  exact (Nat.mul_le_mul hk hn).trans v

theorem Ready.common_family (p : Ready big i h s R J K)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) (lp : 0 < L) :
    Common t ((relatives s R)^N) J s R := by
  refine Ready.common p ?_ fits
  intro x hx y hy
  apply pow_subset_pow_right (Ready.has_one p) lp
  rw [pow_one]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem Ready.common_orbit (p : Ready big i h s R J K) (U : Rot E)
    (fits : (2*L)*(openingPowers t*(2*arcLength t)) ≤ N)
    (inside : C ⊆ (relatives s R)^L) :
    Common t ((relatives s R)^N) J (univ : Finset C) (fun X : C => U⁻¹ * (X:Rot E)) := by
  refine Ready.common p ?_ fits
  intro X _ Y _
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have z := mul_mem_mul (word_inv (relatives_inv s R) (inside X.property)) (inside Y.property)
  rwa [two_mul,pow_add]

end Sketch
end BGT.Gap.Power.Rotations
