/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestrictedDegree

/-! Projecting onto the remaining directions reduces the second-chaos contribution to the signed sampling variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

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

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]


theorem residual_variance (big : 6000001 ≤ t) {j : ℕ} (up : j ≤ 4950)
    (d : a ≤ 4*invPower t j) (e : b ≤ invPower t 8500*a) :
    3*(invPower t 293589)^2+invPower t 293589/2*b ≤ invPower t (302001+j) := by
  have h := mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_left d (invPower_pos big _).le))
    (invPower_pos big 293589).le
  rw [mul_left_comm (invPower t 8500),invPower_mul,mul_left_comm (invPower t 293589),
    invPower_mul] at h
  rw [invPower_pow]
  linarith only [h,invPower_mono big (by omega : 293589+(8500+j) ≤ 293589*2),
    invPower_gain big (by omega : 302001+j < 293589+(8500+j)) (by norm_num : (5:ℝ) ≤ 6000001)]

theorem energy_by_rank {j : ℕ} (p : 0 < b)
    (d : a ≤ b*invPower t j) :
    a*(4/b) ≤ 4*invPower t j := by
  refine (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 4/b)).trans_eq ?_
  field_simp

variable (b : OrthonormalBasis D ℝ X)

theorem Selected.residual_sample (s : Selected big k u B ν x M T) (nc : Fintype.card D = t^293589)
    {H : Submodule ℝ F} {j : ℕ} (up : j ≤ 4950) (d : (finrank ℝ H : ℝ) ≤ dR F*invPower t j)
    (deg : ∀ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F,
      arraySq (dyadArray e (projected H (kept ν t x M T))) ≤
      invPower t 8500*meanSq (projected H (kept ν t x M T))) :
    ∃ P : F ⊗[ℝ] X, ‖P‖ ≤ power t 300000 ∧
      ‖signedSample b (outerField (projected H (kept ν t x M T))) P-
        moment (projected H (kept ν t x M T))‖^2 ≤ invPower t (302000+j) := by
  let := borel (F ⊗[ℝ] X)
  let : BorelSpace (F ⊗[ℝ] X) := ⟨rfl⟩
  let e := stdOrthonormalBasis ℝ F
  have c := outer_cont (projected_cont H s.smooth.cont)
  have w := outer_bound (projected_le H s.smooth.bound)
  have v := signed_variance e b c w
  rw [nc] at v
  have h := v.trans (residual_variance big up
    ((s.projected_energy H).trans (energy_by_rank dR_pos d)) (deg e))
  have l : (∫ P : F ⊗[ℝ] X, ‖P‖^2 ∂stdGaussian (F ⊗[ℝ] X)) ≤ power t 593589 := by
    rw [gaussNormSq,dR,finrank_tensorProduct,finrank_eq_card_basis b.toBasis,nc]
    exact Nat.cast_le.mpr (((Nat.mul_le_mul_right _ s.family.dim).trans
      (pow_add t 300000 293589).ge).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨P,m,n⟩ := joint_choice (invPower_pos big (302001+j)) (power_pos big 593589)
    (sample_error_int b c w) (gaussPow 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) h l
  exact ⟨P,matrix_size_budget big n,m.trans (invPower_gain big (by omega) (by norm_num))⟩

end Sketch
end BGT.Gap.Power.Rotations
