/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Means

/-! A simultaneous estimate for sharply reweighted samples. The reciprocal of the smallest allowed weight only enters the additive slack in the original comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped RealInnerProductSpace

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {law : Law E} {A : Finset (Rot E)} {X : Rot E} {ε ρ β m B : ℝ}

def shift (X : Rot E) (f : Rot E → V) (U : Rot E) := f (X*U)

theorem Law.le_mean (law : Law E) {f : Rot E → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) :
    c ≤ law.mean f := by
  refine le_trans (law.mean_const c).ge ?_
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _) (law.pos _ hi)

theorem Law.factor (law : Law E) (c : ℝ) (f : Rot E → ℝ) :
    law.mean (fun U => c*f U) = c*law.mean f := by
  simp only [Law.mean,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

structure TiltBound (W : Rot E → ℝ) (ρ ε β m B : ℝ) : Prop where
  positive : 0 < m
  lower : ∀ U, m ≤ W U
  upper : ∀ U, W U ≤ B
  compare : ∀ U Y, ‖op U-op Y‖ ≤ ρ → W U ≤ (1+ε)*W Y
  slack : β*B ≤ ε*m

variable {W : Rot E → ℝ}

theorem TiltBound.wp (b : TiltBound W ρ ε β m B) (U) : 0 < W U :=
  b.positive.trans_le (b.lower U)

theorem TiltBound.mean_pos (b : TiltBound W ρ ε β m B) (law : Law E) : 0 < law.mean W :=
  b.positive.trans_le (law.le_mean b.lower)

theorem TiltBound.shifted (b : TiltBound W ρ ε β m B) (X : Rot E) :
    TiltBound (shift X W) ρ ε β m B := by
  refine ⟨b.positive,fun U => b.lower _,fun U => b.upper _,fun U Y h => b.compare _ _ ?_,b.slack⟩
  rw [map_mul,map_mul,← mul_sub,op_left]
  exact h

theorem TiltBound.mean_shift (b : TiltBound W ρ ε β m B)
    (h : law.Compares A ρ ε β) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (x : X ∈ A) : law.mean (shift X W) ≤ (1+4*ε)*law.mean W := by
  have c := h _ x W (fun U => (1+ε)*W U) B (fun U => (b.wp U).le)
    b.upper (fun U => mul_nonneg (by linarith) (b.wp _).le) b.compare
  rw [law.factor] at c
  have gap := mul_nonneg (sub_nonneg.mpr small)
    (mul_nonneg ep (b.mean_pos law).le)
  unfold shift
  linarith [b.slack.trans (mul_le_mul_of_nonneg_left (law.le_mean b.lower) ep)]

theorem TiltBound.back (b : TiltBound W ρ ε β m B)
    (h : law.Compares A ρ ε β) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (inv : X⁻¹ ∈ A) : law.mean W ≤ (1+4*ε)*law.mean (shift X W) := by
  have eq : shift X⁻¹ (shift X W) = W := by
    funext U
    simp [shift]
  simpa only [eq] using (b.shifted X).mean_shift h ep small inv

theorem TiltBound.joint (b : TiltBound W ρ ε β m B)
    (h : law.Compares A ρ ε β) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (x : X ∈ A) (f : Rot E → ℝ) (fp : ∀ U, 0 ≤ f U) (bound : ∀ U, f U ≤ 2)
    (step : ∀ U Y, ‖op U-op Y‖ ≤ ρ → f U ≤ f Y + ε) :
    law.mean (fun U => W (X*U) * f (X*U)) ≤
      law.mean (fun U => W U*f U) + 12*ε*law.mean W := by
  let G := fun U => W U * f U
  have gp (U) : 0 ≤ G U := mul_nonneg (b.wp U).le (fp U)
  have wp := b.mean_pos law
  have nonneg := law.le_mean gp
  have l : law.mean G ≤ 2 * law.mean W := by
    rw [← law.factor]
    apply sum_le_sum
    intro i hi
    change law.mass i * G i.2 ≤ law.mass i * (2*W i.2)
    apply mul_le_mul_of_nonneg_left _ (law.pos i hi)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (bound _) (b.wp _).le
  have c := h _ x G (fun U => (1+ε)*(G U+ε*W U)) (B*2) gp
    (fun U => mul_le_mul (b.upper U) (bound U) (fp U) ((b.wp _).le.trans (b.upper U)))
    (fun U => mul_nonneg (by linarith) (add_nonneg (gp U) (mul_nonneg ep (b.wp U).le))) (by
      intro U Y close
      refine (mul_le_mul (b.compare U Y close) (step U Y close) (fp U)
        (mul_nonneg (by linarith) (b.wp _).le)).trans_eq ?_
      unfold G; ring)
  rw [law.factor,law.mean_add,law.factor] at c
  have slack := b.slack.trans (mul_le_mul_of_nonneg_left (law.le_mean b.lower) ep)
  have a := mul_nonneg (sub_nonneg.mpr small)
    (mul_nonneg ep (add_nonneg nonneg (mul_nonneg ep wp.le)))
  have q := mul_nonneg (sub_nonneg.mpr small) (mul_nonneg ep wp.le)
  refine c.trans ?_
  change _ ≤ law.mean G + _
  linarith [mul_le_mul_of_nonneg_left l ep]

end BGT.Gap.Power.Rotations
