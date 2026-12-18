/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpinScore

/-! For an independent pair the integral of the squared velocity component is at most one. This controls the cost of every step of a quarter turn. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def speedSq (f : F → F) (z : F × F) := ⟪f z.1,z.2⟫^2

theorem speed_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (speedSq f) (twins F) := by
  refine (pull_int twins_snd (gaussPow (F := F) 2)).mono'
    (by unfold speedSq; fun_prop) (.of_forall fun p => ?_)
  rw [speedSq,Real.norm_of_nonneg (sq_nonneg _),← sq_abs,real_inner_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) (inner_estimate _ (b _)) _

theorem speed_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ p, speedSq f p ∂twins F) = meanSq f := by
  rw [integral_prod _ (speed_int c b)]
  exact integral_congr_ae (.of_forall fun g => gauss_sq (f g))

theorem score_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) :
    Integrable (spinScore f v) (twins F) :=
  ((pull_int twins_fst (gaussPow (F := F) 2)).const_mul _).add ((speed_int c b).const_mul _)

theorem score_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) :
    (∫ p, spinScore f v p ∂twins F) ≤ 2*v^4*dR F+2*v^2 := by
  change (∫ p, 2*v^4*‖p.1‖^2+2*v^2*speedSq f p ∂twins F) ≤ _
  rw [integral_add ((pull_int twins_fst (gaussPow (F := F) 2)).const_mul _)
    ((speed_int c b).const_mul _),integral_const_mul,integral_const_mul,speed_avg c b,
    pull_avg twins_fst (gaussPow (F := F) 2),gaussNormSq]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (meanSq_le b))

def stepScore (f : F → F) (v : ℝ) (j : ℕ) (p : F × F) :=
  spinScore f v (spinPair (j*v) p) + spinScore f v (spinPair (j*v+v) p)

theorem step_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (j : ℕ) :
    Integrable (stepScore f v j) (twins F) :=
  int_add (pull_int (spin_law _) (score_int c b v)) (pull_int (spin_law _) (score_int c b v))

theorem step_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (j : ℕ) :
    (∫ p, stepScore f v j p ∂twins F) ≤ 4*v^4*dR F+4*v^2 := by
  have a := score_int c b v
  unfold stepScore
  rw [integral_add (pull_int (spin_law _) a) (pull_int (spin_law _) a),
    pull_avg (spin_law _) a,pull_avg (spin_law _) a]
  linarith only [score_avg c b v]

end Sketch
end BGT.Gap.Power.Rotations
