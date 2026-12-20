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



set_option exponentiation.threshold 25000000
variable {Q T u m t : ℕ}
def ShorterPacking (Q T₀ : ℕ) :=
  ∀ v ≥ Q, v < T₀ → ∀ x ≥ v, ∀ m : ℕ, 0 < m → m*Q^3000001 ≤ v^3000001 →
    CoveredProducts (2^(v^1899998)) m (2^(m*x^1899999)) (x^4900004)


def RecursiveStep (Q : ℕ) :=
  ∀ T ≥ Q, ShorterPacking Q T → ∀ u ≥ T, ∀ m : ℕ, 0 < m → m*Q^3000001 ≤ T^3000001 →
    CoveredProducts (2^(T^1899998)) m (2^(m*u^1899999)) (u^4900004)

theorem RecursiveStep.below (step : RecursiveStep Q) (T : ℕ) : ShorterPacking Q T := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro v vq vt
    exact step v vq (ih v vt)

theorem RecursiveStep.apply (step : RecursiveStep Q) (large : Q ≤ T)
    (le : T ≤ u) (mp : 0 < m) (space : m*Q^3000001 ≤ T^3000001) :
    CoveredProducts (2^(T^1899998)) m (2^(m*u^1899999)) (u^4900004) :=
  step T large (step.below T) u le m mp space

theorem RecursiveStep.wide (step : RecursiveStep Q) (pos : 0 < Q) (large : Q^3000001 ≤ t) (le : t ≤ u) :
    CoveredProducts (2^(t^1899998)) (t^3000000) (2^(u^4900000)) (u^4900004) := by
  have a := (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) Q).trans large
  intro F _ _ _ _ W B dim card sep cover
  have tp : 0 < t := by omega
  have sz : t^3000000 ≤ u^3000001 := (Nat.pow_le_pow_left le _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have r := step.apply a le (by positivity : 0 < t^3000000)
    ((Nat.mul_le_mul_left (t^3000000) large).trans_eq (pow_succ t 3000000).symm) W B dim card sep cover
  apply r.trans_le
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_right _ sz).trans_eq (pow_add u 3000001 1899999).symm

theorem RecursiveStep.rotation (step : RecursiveStep Q) (big : 6000003 ≤ Q)
    (large : Q^3000001 ≤ t) :
    RotationPacking (2^(t^1900000)) (t^3000000) (2^(t^4900000)) := by
  have a := (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) Q).trans large
  apply fixed_upgrade (r := 2450000) (j := 550001) (l := 1349996) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i _ u y F _ _ _ _ W B dim size sep _ cover
  exact step.wide (by omega) large y.lower W B dim size sep cover

end Sketch
end BGT.Gap.Power.Rotations
