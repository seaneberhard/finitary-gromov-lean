/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMatrix
public import PowerGap.FieldColumn
public import PowerGap.OffLineCorrelation

/-! Pass from a group commutator to a quadratic matrix expression with a cubic error. -/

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

variable {h q : ℝ} {Q : Submodule ℝ E} {μ : Law E} {Y R S : Rot E}

def pulse (Y R S : Rot E) :=
  (R⁻¹*Y*R) * (S⁻¹*Y*S) * (R⁻¹*Y*R)⁻¹ * (S⁻¹*Y*S)⁻¹

theorem pulse_bounds (a : ‖offset Y‖ ≤ h) (R S : Rot E) :
    ‖offset (pulse Y R S)‖ ≤ 2*h^2 ∧
    ‖offset (pulse Y R S) - lieDelta (back R (offset Y)) (back S (offset Y))‖ ≤ 4*h^3 := by
  have w (U : Rot E) : ‖op (U⁻¹*Y*U)-1‖ ≤ h := by
    rw [shift_back]
    exact (back_bound _ _).trans a
  have c := pulse_remainder (w R) (w S)
  rw [shift_back,shift_back] at c
  exact c

theorem pulse_estimate (a : ‖offset Y‖ ≤ h)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q)
    (p : LinePair J K Q x z) :
    twoDraw μ (fun R S => bracketEntry (offset Y) (offset Y) x z R S ^ 2) ≤
      (q+4*h^3)^2 := by
  refine (two_draw_le μ (g := fun _ _ => (q+4*h^3)^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := (pulse_bounds a r.2 s.2).2
    rw [norm_sub_rev] at b
    exact (sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) ((m r hr s hs).perturb b _ _ p) 2)
  · simp only [twoDraw,Law.mean_const]

theorem offset_adj_error (Y : Rot E) :
    ‖offset Y + adjoint (offset Y)‖ ≤ ‖offset Y‖^2 := by
  have u : adjoint (op Y)*op Y = 1 := by
    rw [reverse_adj,← map_mul,inv_mul_cancel,map_one]
  have i : offset Y + adjoint (offset Y) = -(adjoint (offset Y) * offset Y) := by
    rw [offset,map_sub,adjoint_one,sub_mul,mul_sub,u,mul_one,one_mul]
    abel
  rw [i,norm_neg,sq]
  exact (norm_mul_le _ _).trans_eq (by rw [adjoint.norm_map])

end Sketch
end BGT.Gap.Power.Rotations
