/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Factors
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Exact order constraints in the small projective cases. For the
automorphism action on an elementary abelian group it suffices to
embed the automorphism group in the corresponding matrix group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical
open scoped commutatorElement

open scoped BigOperators

def matrixOrder (p r : ℕ) := ∏ i : Fin r, (p^r - p^(i : ℕ))

variable {p r : ℕ}

theorem auto_dvd {E : Type} [CommGroup E] [Finite E] [Fact p.Prime]
    [Module (ZMod p) (Additive E)] :
    Nat.card (MulAut E) ∣ matrixOrder p (finrank (ZMod p) (Additive E)) := by
  let : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let r := finrank (ZMod p) (Additive E)
  let b := Module.finBasis (ZMod p) (Additive E)
  let a := LinearMap.toMatrixAlgEquiv b
  let ρ := autoRep p (MonoidHom.id (MulAut E))
  let f : MulAut E →* Matrix.GeneralLinearGroup (Fin r) (ZMod p) :=
    (Units.map a.toMonoidHom).comp ρ.asGroupHom
  have inj : Function.Injective f := by
    intro x y e
    apply auto_injective (p := p)
    apply a.injective
    exact congrArg Units.val e
  have h := Subgroup.card_dvd_of_injective f inj
  rw [Matrix.card_GL_field,ZMod.card] at h
  exact h

theorem matrixOrder22 : matrixOrder 2 2 = 6 := by decide
theorem matrixOrder32 : matrixOrder 3 2 = 48 := by decide
theorem matrixOrder24 : matrixOrder 2 4 = 20160 := by decide

theorem weight_of_prime (hp : p.Prime) : weight p = 1 := by
  rw [weight,Nat.primeFactorsList_prime hp,List.length_singleton]

theorem matrixWeight22 : weight (matrixOrder 2 2) = 2 := by
  rw [matrixOrder22,show 6 = (2:ℕ)*3 by decide,weight_mul (by decide) (by decide),
    weight_of_prime (by decide : Nat.Prime 2),weight_of_prime (by decide : Nat.Prime 3)]

theorem matrixWeight32 : weight (matrixOrder 3 2) = 5 := by
  rw [matrixOrder32,show 48 = (2:ℕ)*(2*(2*6)) by decide,
    weight_mul (by decide) (by decide),weight_mul (by decide) (by decide),
    weight_mul (by decide) (by decide),weight_of_prime (by decide : Nat.Prime 2),
    ← matrixOrder22,matrixWeight22]

theorem matrixWeight24 : weight (matrixOrder 2 4) = 10 := by
  rw [matrixOrder24,show 20160 = (48:ℕ)*(2*(6*(5*7))) by decide,
    weight_mul (by decide) (by decide),weight_mul (by decide) (by decide),
    weight_mul (by decide) (by decide),weight_mul (by decide) (by decide),
    weight_of_prime (by decide : Nat.Prime 2),weight_of_prime (by decide : Nat.Prime 5),
    weight_of_prime (by decide : Nat.Prime 7),← matrixOrder22,matrixWeight22,
    ← matrixOrder32,matrixWeight32]

end BGT.Gap.Power.Length
