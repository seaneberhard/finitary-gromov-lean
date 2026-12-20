/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanSquare

/-! The corresponding first moment keeps the full rank saving, including at order zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable [Nontrivial E]

theorem loop_unweighted (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 5*k+4 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E * (tower t 1164770)⁻¹ := by
  apply expect_double b law (fun i j U =>
    localDiff (units4 J K) P B X (spun Z U) k (crossGen (b i) (b j)))
  intro i j
  have c := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have v := p.tangent s (cross_skew _ _) c
  exact (v.trace big dim x z (mul_small y c) k).mean big a (v.admissible _) small

theorem first_cost {d r δ : ℝ} (hd : 0 < d) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    8*d*δ + (k+1:ℝ) * (8*(2*(4*r*d⁻¹)+d⁻¹)) ≤ 64*(k+1:ℝ)*(r+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    hδ (by positivity : (0:ℝ) ≤ 8*d)) le_rfl) ?_
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem trace_residual_mean (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 5*k+4 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum (units4 J K) B X (spun Z U) k)| ≤
      64*(k+1:ℝ)*(dR Q+1)*(dR E)⁻¹ := by
  obtain ⟨P,h⟩ := shield Q (units4 J K)
  let c := stdOrthonormalBasis ℝ E
  have l := loop_unweighted c big dim a s h x z y small
  have w := expect_le_abs law
    (fun U => fullDiff_bound c (units4_bound s) h y x (spun_small z U) k)
  rw [expect_sub] at w
  have aux {a b r q : ℝ} (e : |a| ≤ r) (f : |a-b| ≤ q) : |b| ≤ r+q := by
    simpa only [sub_sub_cancel] using (abs_sub a (a-b)).trans (add_le_add e f)
  exact (aux l w).trans (first_cost dR_pos (stride_dimension big dim) k)

end Sketch
end BGT.Gap.Power.Rotations
