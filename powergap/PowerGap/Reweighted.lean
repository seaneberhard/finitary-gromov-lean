/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Tilt

/-! Comparison of the normalized tilted means of Hilbert space tests. This controls both first moments and matrix second moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped RealInnerProductSpace

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {law : Law E} {A : Finset (Rot E)} {X : Rot E} {ε ρ β m B : ℝ}
  {W : Rot E → ℝ}

theorem ratio_change {a x b y : ℝ} (p : 0 < x) (q : 0 < y)
    (ap : 0 ≤ a) (a2 : a ≤ 2*x) (h : b ≤ a+12*ε*x)
    (back : x ≤ (1+4*ε)*y) (ep : 0 ≤ ε) (small : ε ≤ 1) :
    b/y - a/x ≤ 68*ε := by
  have nonneg := div_nonneg ap p.le
  have two := (div_le_iff₀ p).mpr a2
  rw [sub_le_iff_le_add,div_le_iff₀ q]
  calc
    _ ≤ a+12*ε*x := h
    _ = (a/x+12*ε)*x := by rw [add_mul,div_mul_cancel₀ _ p.ne']
    _ ≤ (a/x+12*ε)*((1+4*ε)*y) := mul_le_mul_of_nonneg_left back (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ q.le
      linarith [mul_le_mul_of_nonneg_left two ep,mul_le_mul_of_nonneg_left small ep]

theorem TiltBound.normalized (b : TiltBound W ρ ε β m B)
    (h : law.Compares A ρ ε β) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (x : X ∈ A) (inv : X⁻¹ ∈ A) (f : Rot E → ℝ)
    (fp : ∀ U, 0 ≤ f U) (bound : ∀ U, f U ≤ 2)
    (step : ∀ U Y, ‖op U-op Y‖ ≤ ρ → f U ≤ f Y + ε) :
    law.mean (fun U => W (X*U) * f (X*U)) / law.mean (shift X W) -
    law.mean (fun U => W U * f U) / law.mean W ≤ 68*ε := by
  refine ratio_change (b.mean_pos law) ((b.shifted X).mean_pos law)
    (law.le_mean fun U => mul_nonneg (b.wp U).le (fp U)) ?_
    (b.joint h ep small x f fp bound step) (b.back h ep small inv) ep small
  rw [← law.factor]
  apply sum_le_sum
  intro i hi
  change law.mass i * (W i.2*f i.2) ≤ law.mass i * (2*W i.2)
  apply mul_le_mul_of_nonneg_left _ (law.pos i hi)
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (bound _) (b.wp _).le

def Law.tilt (law : Law E) (W : Rot E → ℝ) (f : Rot E → V) :=
  (law.mean W)⁻¹ • law.mean (fun U => W U • f U)

theorem TiltBound.evaluate (b : TiltBound W ρ ε β m B) (law : Law E)
    (f : Rot E → V) (v : V) :
    law.mean (fun U => W U*(1+⟪f U,v⟫)) / law.mean W = 1 + ⟪law.tilt W f,v⟫ := by
  simp only [mul_add,mul_one,Law.mean_add,inv_mul_cancel₀ (b.mean_pos law).ne',
    Law.tilt,real_inner_smul_left,Law.mean_inner,div_eq_inv_mul]

theorem TiltBound.tilt_shift (b : TiltBound W ρ ε β m B)
    (h : law.Compares A ρ ε β) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (x : X ∈ A) (inv : X⁻¹ ∈ A) (f : Rot E → V) (bound : ∀ U, ‖f U‖ ≤ 1)
    (step : ∀ U Y, ‖op U-op Y‖ ≤ ρ → ‖f U-f Y‖ ≤ ε) :
    ‖law.tilt (shift X W) (shift X f) - law.tilt W f‖ ≤ 68*ε := by
  apply norm_from_tests
  intro v hv
  rw [inner_sub_left]
  have smallV (U) := abs_le.mp ((inner_estimate (f U) hv).trans (bound U))
  have quick (U Y) (le : ‖op U-op Y‖ ≤ ρ) : 1+⟪f U,v⟫ ≤ 1+⟪f Y,v⟫+ε := by
    have e := (le_abs_self _).trans ((inner_estimate _ hv).trans (step U Y le))
    rw [inner_sub_left] at e
    linarith
  have c := b.normalized h ep small x inv (fun U => 1+⟪f U,v⟫)
    (fun U => by linarith [smallV U]) (fun U => by linarith [smallV U]) quick
  have e := (b.shifted X).evaluate law (shift X f) v
  have d := b.evaluate law f v
  unfold shift at c e ⊢
  linarith

end BGT.Gap.Power.Rotations
