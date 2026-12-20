/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadLaw
public import PowerGap.RayOperator
public import PowerGap.KernelFlip

/-! Directional energy of a law and a second averaging step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def beam (ν : Law E) (B : E →L[ℝ] E) (x : E) :=
  ν.mean (fun V => ‖B (V⁻¹ x)‖^2)

def smoothBeam (μ ν : Law E) (B : E →L[ℝ] E) (x : E) :=
  μ.mean (fun U => beam ν B (U⁻¹ x))

theorem avg_mono (μ : Law E) {f g : Rot E → ℝ} (h : ∀ X, f X ≤ g X) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i.2) (μ.pos i hi)

theorem avg_switch (μ ν : Law E) (f : Rot E → Rot E → ℝ) :
    μ.mean (fun U => ν.mean (fun V => f U V)) =
    ν.mean (fun V => μ.mean (fun U => f U V)) := by
  simp only [Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem beam_scale (ν : Law E) (B : E →L[ℝ] E) (c : ℝ) (x : E) :
    beam ν B (c • x) = c^2*beam ν B x := by
  simp only [beam,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,expect_scale]

theorem beam_cap (ν : Law E) (h : ∀ x, ‖x‖ = 1 → beam ν B x ≤ a) (x : E) :
    beam ν B x ≤ a*‖x‖^2 := by
  by_cases e : x = 0
  · simp [e,beam,Law.mean_const]
  have p := norm_pos_iff.mpr e
  have t : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  have w := h _ t
  rw [beam_scale,inv_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < ‖x‖^2)] at w
  exact w

theorem beam_unit (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) :
    |beam ν B x| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ beam ν B x from sum_nonneg fun i hi =>
    mul_nonneg (ν.pos i hi) (sq_nonneg _))]
  apply Law.mean_le
  intro U
  have k := (B.le_opNorm (U⁻¹ x)).trans (mul_le_mul_of_nonneg_right nb (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map,one_mul] at k
  exact pow_le_one₀ (norm_nonneg _) (k.trans nx)

theorem beam_update [DecidableEq (Rot E)] (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1)
    (B : E →L[ℝ] E) (x : E) :
    beam (restarted μ ν tp ts) B x = θ*‖B x‖^2+(1-θ)*smoothBeam μ ν B x := by
  rw [beam,restarted_mean]
  simp only [smoothBeam,beam,mul_inv_rev,inv_one]
  rfl

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
