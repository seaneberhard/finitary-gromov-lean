/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcNet
public import PowerGap.ArcTrial

/-! Every twisted product has a rounded representative with small error on the current projected mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

structure ArcOrbit (D : Finset (Rot E)) (t q j : ℕ) (P : Submodule ℝ E)
    (b c : Finset (Rot E)) : Prop where
  step : j < t^1164650
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b 1
  net : ArcNet D t (orbitLength t q j) P c
  nonempty : 1 ∈ D → b.Nonempty

theorem ArcOrbit.round (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (v : ArcOrbit D t q j P b c) (u : U ∈ D^(2*q)) (sub : a ⊆ b) (ne : a.Nonempty) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ invPower t 200 ∧
        ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ invPower t 1898799 := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, ArcRound D t (orbitLength t q j) P (x.1*U*x.2⁻¹) V := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,fun x hx => ⟨(z x hx).1,arc_ray_norm ne fun V hv =>
    (z x hx).2 V (v.words (sub hv))⟩⟩

theorem arc_fine (big : 6000001 ≤ t) : 2 * invPower t 200 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (invPower_tiny big (by decide)) (by norm_num)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
