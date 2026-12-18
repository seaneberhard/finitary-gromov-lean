/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RetentionRate

/-! A short rotation of a low-rank projection contracts any prescribed residual matrix of small sum of squares. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

def Drops (P : Submodule ℝ E) (S : Finset (Rot E)) (z : ℝ) (m : ℕ) :=
  ∀ i < m, ∀ X : E →L[ℝ] E, ‖X‖ ≤ 1 → ‖vec X‖^2*z^i ≤ (finrank ℝ E:ℝ) →
    ∃ V ∈ S, ‖vec (tilted P V * X)‖^2*z^(i+1) ≤ (finrank ℝ E:ℝ)

theorem drop_projection [DecidableEq (Rot E)] {m q : ℕ} {z w : ℝ}
    (dp : 0 < (finrank ℝ E:ℝ)) (zp : 1 ≤ z)
    (one : 1 ∈ A) (word : law.Short A q)
    (s : |θ| ≤ ‖law.mean (tilted P)‖)
    (cut : ‖Qᗮ.starProjection*(law.mean (tilted P)-θ • 1)‖ ≤ δ)
    (item : 4*(finrank ℝ P:ℝ)*z ≤ finrank ℝ E) (fee : 4*z^m ≤ w)
    (fit : (8*(finrank ℝ Q:ℝ)+2*finrank ℝ E*δ^2)*w^2 ≤ finrank ℝ E) :
    Drops P (A^q) z m := by
  intro i hi X p small
  have g : 4*z^(i+1) ≤ w := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ zp hi)
    (by norm_num : (0:ℝ) ≤ 4)).trans fee
  have y := tilt_mean_effect P dp p s cut
    ((mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans zp) _)).trans g) fit
  have c := retention_rate dp zp (sq_nonneg _) item g small y
  obtain ⟨V,h,v⟩ := short_min one word (fun U => ‖vec (tilted P U * X)‖^2)
  exact ⟨V,h,(mul_le_mul_of_nonneg_right v (pow_nonneg (zero_le_one.trans zp) _)).trans c⟩

end Sketch
end BGT.Gap.Power.Rotations
