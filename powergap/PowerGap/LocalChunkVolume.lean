/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkPrice

/-! Initial nets at a fixed coarse scale and the ambient volume estimate for separated words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_volume (d : finrank ℝ (F' i) ≤ m) (high : 16*m^2 ≤ N) :
    Shadow P i S (1/2000) (2^N) := by
  apply shadow_net (by norm_num)
  intro A _ g
  have a := ball_count A (fun X => op (P i X)) (l := 16)
    (by norm_num : (0:ℝ) < 1/4000)
    (by norm_num : (1:ℝ)+1/4000 ≤ 2^16*(1/4000)) (fun _ _ => norm_op _)
    (fun X x Y y e => (by norm_num : (1:ℝ)/4000 + 1/4000 ≤ 1/2000).trans
      (g _ x _ y e).le)
  rw [← (LinearMap.toContinuousLinearMap :
    (F' i →ₗ[ℝ] F' i) ≃ₗ[ℝ] F' i →L[ℝ] F' i).finrank_eq,finrank_linearMap,← sq] at a
  exact a.trans (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left d 2)).trans high))

end Sketch
end BGT.Gap.Power.Rotations
