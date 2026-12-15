import Vtlean.Finitary.IntegralNonVNReduction
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-! # Faithful scalar transport of actual integral conjugation -/

namespace Vtlean.Finitary

open scoped IsMulCommutative
open Matrix

variable {G : Type*} [Group G]

/-- Casting each integral coordinate is an actual integral linear map. -/
def intCoordinateCast (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → R) :=
  (show (Fin n → ℤ) →+ (Fin n → R) from
    { toFun := fun x i => (x i : R)
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }).toIntLinearMap

theorem intCoordinateCast_injective (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    Function.Injective (intCoordinateCast R n) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

/-- Coordinates of the actual abelian subgroup over any commutative scalar ring. -/
noncomputable def scalarIntegralCoordinates (R : Type*) [CommRing R] {n : ℕ} {A : Subgroup G}
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    Additive A →ₗ[ℤ] (Fin n → R) :=
  (intCoordinateCast R n).comp b.equivFun.toLinearMap

theorem scalarIntegralCoordinates_injective (R : Type*) [CommRing R] [CharZero R]
    {n : ℕ} {A : Subgroup G} [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) :
    Function.Injective (scalarIntegralCoordinates R b) :=
  (intCoordinateCast_injective R n).comp b.equivFun.injective

/-- The integral representation is mapped to the actual scalar matrix group. -/
noncomputable def scalarIntegralConjugation (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) :
    G →* Matrix.GeneralLinearGroup (Fin n) R :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom R)).comp (integralConjugation A b)

theorem scalarIntegralConjugation_val (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) :
    (scalarIntegralConjugation R A b g).val = (integralConjugation A b g).val.map
      (Int.castRingHom R) := rfl

/-- In characteristic zero scalar extension embeds the entire actual integral matrix group. -/
theorem integralGL_cast_injective (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom R)) := by
  intro x y h
  apply Units.ext
  ext i j
  exact Int.cast_injective (congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) R => u.val i j) h)

/-- The scalar representation retains the kernel of the actual conjugation action. -/
theorem scalarIntegralConjugation_ker (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) :
    (scalarIntegralConjugation R A b).ker = (MulAut.conjNormal : G →* MulAut A).ker := by
  rw [scalarIntegralConjugation, MonoidHom.ker_comp_of_injective _ _
    (integralGL_cast_injective R n), integralConjugation_ker]

/-- Infinite actual conjugation image remains infinite after characteristic-zero scalar transport. -/
theorem infinite_scalarIntegralConjugation_range (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    [Infinite (MulAut.conjNormal : G →* MulAut A).range] :
    Infinite (scalarIntegralConjugation R A b).range := by
  have := infinite_integralConjugation_range A b
  exact infinite_range_comp_of_injective _ _ (integralGL_cast_injective R n)

/-- The actual scalar matrix action agrees with the original conjugation
on every embedded lattice point. -/
theorem scalarIntegralConjugation_mulVec (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) (x : Additive A) :
    (scalarIntegralConjugation R A b g).val *ᵥ scalarIntegralCoordinates R b x =
      scalarIntegralCoordinates R b (abelianConjugationLinear A g x) := by
  ext i
  change ((integralConjugation A b g).val.map (Int.castRingHom R) *ᵥ
    ((Int.castRingHom R) ∘ b.equivFun x)) i = _
  rw [← RingHom.map_mulVec, integralConjugation_mulVec]
  rfl

/-- Scalar conjugation differences are the images of the original actual
linear differences; no rationality of a containing subspace is needed. -/
theorem scalarIntegralConjugation_difference (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) (x : Additive A) :
    (scalarIntegralConjugation R A b g).val *ᵥ scalarIntegralCoordinates R b x -
      scalarIntegralCoordinates R b x =
      scalarIntegralCoordinates R b (abelianConjugationLinear A g x - x) := by
  rw [scalarIntegralConjugation_mulVec, map_sub]

end Vtlean.Finitary
