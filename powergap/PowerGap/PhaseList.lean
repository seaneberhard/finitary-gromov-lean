/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SineOperator
public import PowerGap.ComplexAxes
public import PowerGap.SymmetricDegree

/-! An orthogonal map commuting with a complex structure gives a list of unit phases realizing every normalized moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

abbrev Axis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

abbrev Labels (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Axis E × Bool

theorem labels_card (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Fintype.card (Labels E) = finrank ℝ E * 2 := by simp [Labels,Axis]

structure Phases (J : E →L[ℝ] E) (V : Rot E) (z : Labels E → ℂ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  power : ∀ k : ℕ, ∑ i, (z i)^k = Fintype.card (Labels E) * rotTrace J (V^k)

variable [Nontrivial E]

theorem tau_axes (d : OrthonormalBasis (Axis E) ℝ E) (X : E →L[ℝ] E) :
    (finrank ℝ E : ℝ) * tau X = ∑ i, ⟪X (d i),d i⟫ := by
  rw [tau_eq,realTr_basis d]
  exact mul_inv_cancel_left₀ dR_pos.ne' _

theorem rot_axes (d : OrthonormalBasis (Axis E) ℝ E) (V : Rot E) (J : E →L[ℝ] E) :
    Fintype.card (Labels E) * rotTrace J V =
      ∑ i, (2:ℂ)*⟨⟪op V (d i),d i⟫,⟪op V (d i),J (d i)⟫⟩ := by
  rw [labels_card,rotTrace,ctau,← mul_sum,Nat.cast_mul,mul_comm (finrank ℝ E : ℂ),
    mul_assoc,Nat.cast_ofNat]
  congr 1
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero,tau_axes d]
  simp only [Complex.im_sum,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    add_zero,tau_axes d,mul_apply_eq_comp,adjoint_inner_left]

theorem imaginary_list (s : ScalarList J K) (a : Commute J (op V)) (nj : J ≠ 0) :
    ∃ z, Phases J V z := by
  have j := (scalar_cases s).1.resolve_left nj
  obtain ⟨d,w,g⟩ := phase_axes j a
  refine ⟨fun b => w b.1,fun b => complex_unit j (d.orthonormal.1 b.1) (g _),?_⟩
  intro k
  rw [Fintype.sum_prod_type,rot_axes d]
  refine sum_congr rfl ?_
  intro i _
  rw [complex_power s nj a (g i) k,first_axis j (d.orthonormal.1 i),
    second_axis j (d.orthonormal.1 i)]
  simp [two_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
