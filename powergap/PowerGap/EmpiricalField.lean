/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PickSample

/-! Choose a small matrix whose signed sample approximates the moment in Hilbert norm. -/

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
  {D : Type} [Fintype D] [Nonempty D] [DecidableEq D] (b : OrthonormalBasis D ℝ X)

theorem Selected.sample (s : Selected big k u B ν x M T) (nc : Fintype.card D = t^293589) :
    ∃ P : F ⊗[ℝ] X, ‖P‖ ≤ power t 300000 ∧
      ‖signedSample b (outerField (kept ν t x M T)) P-moment (kept ν t x M T)‖^2
        ≤ energyRatio t (meanSq (kept ν t x M T))^2*invPower t 302090 := by
  let := borel (F ⊗[ℝ] X)
  let : BorelSpace (F ⊗[ℝ] X) := ⟨rfl⟩
  let e := stdOrthonormalBasis ℝ F
  have v := signed_variance e b (outer_cont s.smooth.cont) (outer_bound s.smooth.bound)
  rw [nc] at v
  have h := v.trans (scaled_variance big s.energy (s.degree_two e))
  have l : (∫ P : F ⊗[ℝ] X, ‖P‖^2 ∂stdGaussian (F ⊗[ℝ] X)) ≤ power t 593589 := by
    rw [gaussNormSq,dR,finrank_tensorProduct,finrank_eq_card_basis b.toBasis,nc]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_right _ s.family.dim).trans (pow_add t 300000 293589).ge)
  have up := zero_lt_one.trans_le (ratio_one big s.energy)
  obtain ⟨P,m,n⟩ := joint_choice (mul_pos (sq_pos_of_pos up) (invPower_pos big 302091)) (power_pos big 593589)
    (sample_error_int b (outer_cont s.smooth.cont) (outer_bound s.smooth.bound)) (gaussPow 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) h l
  exact ⟨P,matrix_size_budget big n,m.trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (invPower_gain big (by decide) (by norm_num)) (sq_nonneg _))⟩

end Sketch
end BGT.Gap.Power.Rotations
