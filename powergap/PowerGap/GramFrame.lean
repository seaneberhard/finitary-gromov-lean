/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramEnergy

/-! A common Bessel bound is paid twice for the sum of the reduced purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

omit [Fintype B] in
theorem carry (L : (B → ℝ) →ₗ[ℝ] C → ℝ) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) =
      ∑ j, energy (L (pair (flip U) (flip T) j)) := by
  rw [← area_flip]
  unfold area
  refine sum_congr rfl fun j _ => congrArg energy ?_
  have v : pair (flip U) (flip T) j = ∑ a, U a j • T a := by
    ext b
    simp [pair,flip]
  ext c
  rw [v,map_sum]
  simp [pair,flip,mul_comm]

theorem pair_bound (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) ≤ r * area (pair (flip U) (flip T)) := by
  rw [carry,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

theorem frame_bound {Y : Z → Type} [∀ i, Fintype (Y i)]
    (L : ∀ i, (B → ℝ) →ₗ[ℝ] Y i → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, ∑ i, energy (L i x) ≤ r * energy x)
    (T : A → B → ℝ) : ∑ i, mass (L i ∘ T) ≤ r^2 * mass T := by
  have u (i : Z) (x : B → ℝ) : energy (L i x) ≤ r * energy x :=
    (single_le_sum (f := fun j => energy (L j x)) (fun _ _ => ep _) (mem_univ i)).trans (k x)
  have p (i : Z) (_ : i ∈ univ) :
      mass (L i ∘ T) ≤ r * area (pair (flip (L i ∘ T)) (flip T)) := by
    rw [← mass_flip]
    exact pair_bound _ (u i) T _
  refine (sum_le_sum p).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rp
  simp only [carry]
  rw [sum_comm,← mass_flip,mass,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
