/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LengthDeficit
public import PowerGap.EnergyVariance

/-! The length part of the orbit loss is negligible. Every remaining witness has substantial energy in its retained transverse component. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 600001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

variable [Nontrivial F]

theorem deficit_budget (big : 600001 ≤ t) {d w y : ℝ} (dim : d ≤ power t 300000)
    (b : temp t*invPower t 450000*w ≤ 32*(temp t*((invPower t 450000)^2*d)+1))
    (h : y ≤ w+d/temp t) : y ≤ invPower t 1245 := by
  have p := power_pos big 450000
  have m : temp t*invPower t 450000 = power t 450000 := by
    rw [invPower,← div_eq_mul_inv,div_eq_iff p.ne',power_mul]
    rfl
  have z : temp t*((invPower t 450000)^2*d) = d := by
    rw [sq,← mul_assoc,← mul_assoc,m,invPower,mul_inv_cancel₀ p.ne',one_mul]
  rw [m,z] at b
  have l : 64*power t 300000 ≤ power t 450000*invPower t 1246 := by
    rw [invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _),mul_assoc,power_mul]
    exact power_gain big (by decide) (by norm_num)
  have v : w ≤ invPower t 1246 := le_of_mul_le_mul_left
    (b.trans ((show 32*(d+1) ≤ 64*power t 300000 by
      linarith only [dim,power_one big 300000]).trans l)) p
  have a : d/temp t ≤ invPower t 1246 := by
    rw [invPower,← one_div,div_le_div_iff₀ (temp_pos big) (power_pos big _),one_mul]
    refine (mul_le_mul_of_nonneg_right dim (power_pos big _).le).trans ?_
    rw [power_mul,temp]
    exact power_mono big (by decide)
  exact h.trans ((add_le_add v a).trans ((two_mul _).symm.le.trans
    (invPower_gain big (by decide) (by norm_num))))

omit [DecidableEq (Rot F)] in
theorem field_deficit (big : 600001 ≤ t) (dim : finrank ℝ F ≤ t^300000)
    (ν : Law F) (p : ‖x‖ = 1) (M : F ⊗[ℝ] F) :
    1-meanSq (fieldAt ν (temp t) x M) ≤ invPower t 1245 := by
  have l : dR F ≤ power t 300000 := Nat.cast_le.mpr dim
  exact deficit_budget big l (raw_deficit ν (temp_pos big) p M
    (invPower_pos big _).le) (by linarith only [clip_mean ν (temp_pos big) p.le M])

theorem Selected.energy (s : Selected big k u B ν x M T) :
    invPower t 1244 < meanSq (kept ν t x M T) :=
  s.large (field_deficit big s.family.dim ν s.unit M)

theorem covariance_margin (big : 600001 ≤ t) {d : ℝ} (p : 0 < d) (dim : d ≤ power t 300000)
    (h : invPower t 1244 < a) :
    invPower t 301245 ≤ a/d-2*(tower t 4)⁻¹ := by
  have l : invPower t 301244 ≤ a/d := by
    rw [show invPower t 301244 = invPower t 1244 / power t 300000 by
      rw [div_eq_mul_inv]; exact (invPower_mul t 1244 300000).symm]
    exact (div_le_div_of_nonneg_left (invPower_pos big 1244).le p dim).trans
      (div_le_div_of_nonneg_right h.le p.le)
  have v : (tower t 4)⁻¹ ≤ invPower t 301245 :=
    (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr (polynomial_le_tower big (by decide) _ (by decide))
  linarith only [v,l,invPower_gain big (by decide : 301244 < 301245)
    (by norm_num : (3:ℝ) ≤ 600001)]

theorem Selected.lower (s : Selected big k u B ν x M T) (z : F) (hz : z ∈ Tᗮ) :
    energyRatio t (meanSq (kept ν t x M T))*invPower t 301245 * ‖z‖^2 ≤ ⟪moment (kept ν t x M T),dyad z⟫ := by
  have e := (s.axis z).2
  rw [starProjection_eq_self_iff.mpr hz] at e
  exact (mul_le_mul_of_nonneg_right (ratio_margin big dR_pos
    (Nat.cast_le.mpr s.family.dim) s.energy) (sq_nonneg _)).trans e

end Sketch
end BGT.Gap.Power.Rotations
