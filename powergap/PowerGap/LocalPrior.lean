/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking
public import PowerGap.FixedScales

/-! Strong induction on the original radius parameter. The cardinality scale may grow without any restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch



set_option exponentiation.threshold 1200000
variable {Q T u m t : ℕ}
def ShorterPacking (Q T₀ : ℕ) :=
  ∀ v ≥ Q, v < T₀ → ∀ x ≥ v, ∀ m : ℕ, m*Q^300001 ≤ v^300001 →
    CoveredProducts (2^(v^194998)) m (2^(x^495000)) (x^495004)


def RecursiveStep (Q : ℕ) :=
  ∀ T ≥ Q, ShorterPacking Q T → ∀ u ≥ T, ∀ m : ℕ, m*Q^300001 ≤ T^300001 →
    CoveredProducts (2^(T^194998)) m (2^(u^495000)) (u^495004)

theorem RecursiveStep.below (step : RecursiveStep Q) (T : ℕ) : ShorterPacking Q T := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro v vq vt
    exact step v vq (ih v vt)

theorem RecursiveStep.apply (step : RecursiveStep Q) (large : Q ≤ T)
    (le : T ≤ u) (space : m*Q^300001 ≤ T^300001) :
    CoveredProducts (2^(T^194998)) m (2^(u^495000)) (u^495004) :=
  step T large (step.below T) u le m space

theorem RecursiveStep.wide (step : RecursiveStep Q) (large : Q^300001 ≤ t) (le : t ≤ u) :
    CoveredProducts (2^(t^194998)) (t^300000) (2^(u^495000)) (u^495004) := by
  have a := (Nat.le_self_pow (by decide : (300001:ℕ) ≠ 0) Q).trans large
  intro F _ _ _ _ W B
  exact step.apply a le ((Nat.mul_le_mul_left (t^300000) large).trans_eq (pow_succ t 300000).symm) W B

theorem RecursiveStep.rotation (step : RecursiveStep Q) (big : 600003 ≤ Q)
    (large : Q^300001 ≤ t) :
    RotationPacking (2^(t^195000)) (t^300000) (2^(t^495000)) := by
  have a := (Nat.le_self_pow (by decide : (300001:ℕ) ≠ 0) Q).trans large
  apply fixed_upgrade (r := 247500) (j := 52501) (l := 142496) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i _ u y F _ _ _ _ W B dim size sep _ cover
  exact step.wide large y.lower W B dim size sep cover

end Sketch
end BGT.Gap.Power.Rotations
