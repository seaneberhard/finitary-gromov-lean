/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscQuadric
public import PowerGap.DiscSweep

/-! First moment budgets for the two complementary triangles. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


theorem radial_norm (p : 0 < N) (a : OnRadius (phase N i) z) : ‖z‖ ≤ 1 := by
  obtain ⟨s,x,y,rfl|rfl⟩ := a
  · rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg x,phase_norm p,mul_one]
  rwa [Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg x,phase_norm p,mul_one]

omit [FiniteDimensional ℝ E] in
theorem coeff_unit (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (u : ‖z‖ ≤ 1) (i : ℕ) : ‖(powerCoeff T x y i : ℂ) * z^i‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,powerCoeff]
  refine (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) u)).trans ?_
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) r).trans ?_)
  exact ((T^i).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q i)).trans s)

omit [FiniteDimensional ℝ E] in
theorem coeff_poly (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (u : ‖z‖ ≤ 1) (i : ℕ) : ‖realPoly i (powerCoeff T x y) z‖ ≤ i := by
  unfold realPoly poly
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := range i) fun j _ => coeff_unit q r s u j

def SweepBound (N m : ℕ) (z₀ : ℕ → ℂ) (f : ℕ → ℝ) (C : ℝ) :=
  (∑ k ∈ range N, ‖down m f (z₀ k)‖ ≤ C*m) ∧
  (∑ k ∈ range N, ‖up m f (z₀ k)‖ ≤ C*m)

theorem SweepBound.mono {f : ℕ → ℝ} (p : SweepBound N m z₀ f ε) (a : ε ≤ η) : SweepBound N m z₀ f η :=
  ⟨p.1.trans (mul_le_mul_of_nonneg_right a (by positivity)),
    p.2.trans (mul_le_mul_of_nonneg_right a (by positivity))⟩

theorem step_bound {f g : ℕ → ℂ} {c : ℝ} (a : ∑ k ∈ range N, ‖f k‖ ≤ ε)
    (b : ∀ k ∈ range N, ‖g k‖ ≤ c) :
    ∑ k ∈ range N, ‖f k + g k‖ ≤ ε + N*c := by
  refine (sum_le_sum fun k _ => norm_add_le (f k) (g k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add a (by simpa using sum_le_sum b)
end Disc

end Sketch
end BGT.Gap.Power.Rotations
