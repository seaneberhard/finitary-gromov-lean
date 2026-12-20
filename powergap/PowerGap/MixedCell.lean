/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedBudget

/-! A matrix supported in a low-dimensional almost invariant space can be tested after recording that space and taking a large colour class. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

variable [Nontrivial F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem mat_adRot (V : Rot F) (z : F ⊗[ℝ] F) :
    mat (adRot V z) = act V (mat z) := mat_act V z

theorem Selected.mixed_cell (h : Selected big k u B ν x M T)
    {Q : Submodule ℝ (F ⊗[ℝ] F)} {z : F ⊗[ℝ] F}
    (dim : finrank ℝ Q ≤ t^188000)
    (stable : Fixed (relatives u B) (fun V => adRot V) Q.starProjection (slack big k 106))
    (m : z ∈ Q) (p : ‖z‖ = 1) :
    ⟪mat (mixed (kept ν t x M T)) z,z⟫ ≤ invPower t 12920 := by
  obtain ⟨x₀,hx⟩ := h.family.ne
  have fixed : Fixed u (fun i => adRot ((B x₀)⁻¹*B i)) Q.starProjection (slack big k 106) :=
    fun i hi => stable _ (mem_image.mpr ⟨(x₀,i),mem_product.mpr ⟨hx,hi⟩,rfl⟩)
  obtain ⟨c,d,w⟩ := record fixed (slack_pos big k _).le (mixed_record_fits big k)
    (mixed_record_room big dim)
  obtain ⟨s,sub,⟨j,hj⟩,l,cost⟩ := select_color c u (fun i => op (B i)) ((weak big).ρ k) h.family.ne
  have keep : price u B ((weak big).ρ k) ≤ 2^(t^567857)*price s B ((weak big).ρ k) :=
    l.trans (Nat.mul_le_mul_right _ d)
  rw [mixed_test h.smooth.cont h.smooth.bound]
  refine h.probe_cell sub keep hj ?_ (by rw [vec_mat,p])
  intro i hi
  rw [← act_rebase (B x₀),← mat_adRot,← mat_adRot,← map_sub]
  have e := w j (sub hj) i (sub hi) (cost j hj i hi) ⟨z,m⟩
  exact (mat_op _).trans (e.trans (mul_le_of_le_one_right (slack_pos big k _).le p.le))

end Sketch
end BGT.Gap.Power.Rotations
