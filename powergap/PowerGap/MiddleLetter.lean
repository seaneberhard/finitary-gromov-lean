/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanAscent

/-! Choose a short middle word by testing the linear average on the Gram matrix of the mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : a.Nonempty) :
    ∃ U ∈ (relatives S R)^(2*q),
      tau (squaredMean a * spun (squaredMean a) U) ≤
        (meanScore a)^2+64*(dR Q+1)*(dR E)⁻¹ := by
  let := Ready.nontrivial p
  have y := (abs_le.mp (d.linear p (small_square h) (square_adj a) (small_square h))).2
  have f : tau (squaredMean a) = meanScore a := (frame_square _).symm
  rw [f,← sq,sub_le_iff_le_add',add_comm] at y
  obtain ⟨x,w,l⟩ := atom_witness y
  exact ⟨x.2,atom_word p d w,by simpa only [add_comm] using l⟩

theorem orbit_round (big : 600001 ≤ t) {D : Finset (Rot E)}
    (one : 1 ∈ D) (sym : D⁻¹ = D) (v : LargeOrbit D t q j b c)
    (u : U ∈ D^(2*q)) (sub : a ⊆ b) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ resolution t (j+1) := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, separation (x.1*U*x.2⁻¹) V ≤ resolution t (j+1) := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net.covers
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,z⟩

end Sketch
end BGT.Gap.Power.Rotations
