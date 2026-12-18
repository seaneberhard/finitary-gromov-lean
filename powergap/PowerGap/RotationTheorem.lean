/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplePrice

/-! A selected input would give contradictory lower and upper bounds for the same covering number. This excludes the final obstruction and proves the rotation estimate. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

theorem Selected.impossible (s : Selected big k u B ν x M T) : False := by
  let I := Fin (t^296239)
  let : NeZero (t^296239) := ⟨(pow_pos (by omega : 0 < t) _).ne'⟩
  let b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I) := EuclideanSpace.basisFun _ _
  have nc : Fintype.card I = t^296239 := Fintype.card_fin _
  have v : k*t^284928 < t^300000 := by
    have g := s.family.room
    have d := finrank_pos (R := ℝ) (M := F)
    omega
  obtain ⟨P,p,e⟩ := s.sample b nc
  have l := s.smooth.sample_price b s.family.dim v ((weak big).large _ v)
    s.cut.rank nc (ratio_one big s.energy) s.lower p e
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega : 1 < t)
      (by decide : 296245 < 296248)) (finrank_pos (R := ℝ) (M := F)))).not_ge
      (s.family.size.trans l)

theorem no_single (t : ℕ) : ¬ SingleObstruction t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s⟩
  exact s.impossible

theorem rotation_saving : RotationSaving :=
  from_single (Eventually.of_forall no_single)

end Sketch
end BGT.Gap.Power.Rotations
