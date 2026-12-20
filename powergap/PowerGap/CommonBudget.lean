/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreCluster
public import PowerGap.CoreFee
public import PowerGap.SieveLevels

/-! Charge the square of the chosen rank on a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

variable [Nontrivial E] [DecidableEq (Rot E)]

abbrev Common (t : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (S : Finset I) (R : I → Rot E) := CoreGuard D J (coreH t) (coreM t) S R

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem common_budget (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E)) :
    CoreBudget E (arcThreshold t e) (tower t 50)⁻¹ (tower t 40)⁻¹
      (coreH t) (coreM t) (t^((Rotations.splitAt e)+25)) := by
  have v := pow_pos (by omega : 0 < t) ((Rotations.splitAt e)+25)
  have x : 4 * t^((Rotations.splitAt e)+25) < finrank ℝ E := by
    have l := g.lo
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 4 < t) v).trans_le
      ((pow_succ' t ((Rotations.splitAt e)+25)).symm.le.trans ((Nat.pow_le_pow_right (by omega)
        (show ((Rotations.splitAt e)+25)+1 ≤ e by unfold Rotations.splitAt; split <;> omega)).trans g.lower))
  exact ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos big e).le,
    arcThreshold_small big g.lo,arcThreshold_few_at (by omega) big g.lo g.upto,
    inv_nonneg.mpr (tower_pos _ _).le,core_room big,x,
    (core_walk big g.max).trans (by exact_mod_cast v),inv_nonneg.mpr (tower_pos _ _).le,
    core_many big g.max⟩

theorem Common.thin [Finite I] (p : Common t D J S R) (big : 6000001 ≤ t)
    (g : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : Early D J (arcThreshold t e) θ) (le : (tower t 39)⁻¹ ≤ δ)
    (room : (2*(Rotations.splitAt e)+200) ≤ e+(j+4))
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ 2^(finrank ℝ E*t^(j+4))) :
    price S R δ ≤ 2^(finrank ℝ E*t^(j+5)) :=
  (CoreGuard.cluster p s b (l := t^50) (q := t^40) (common_budget big g)
    ((core_limit big).trans le) cap).trans (common_total big g.lower room)

end Sketch
end BGT.Gap.Power.Rotations
