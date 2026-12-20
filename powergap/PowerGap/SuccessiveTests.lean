/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualTest

/-! An invariant for an adaptive sequence of tests. The surviving centers need to cover only those products that can still occur after the unused steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable [DecidableEq (Rot E)] {a' d' : Finset (Rot E)} {v : Fin m → F}

def TestChoice (t : ℕ) (D : Finset (Rot E)) (L : F →ₗᵢ[ℝ] E) : Prop :=
  ∀ m < testCount t, ∀ v : Fin m → F, (∀ i, ‖v i‖ = 1) →
    ∀ b : Finset (Rot E), b.Nonempty → (∀ V ∈ b, testBias t/2 ≤ partTrace L V) →
      ∀ (d : Finset (Rot E)) (H : Rot E),
      ∃ x : F, ‖x‖ = 1 ∧ ∃ U ∈ D^testLength t,
        (∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t) ∧
        (∃ b' ⊆ b, b.card ≤ testFactor t*b'.card ∧ ∀ V ∈ b', Kept t L x V) ∧
        ∃ d' : Finset (Rot E), testFactor t^2*d'.card ≤ d.card ∧
          ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d'

structure Surviving (t j : ℕ) (D : Finset (Rot E)) (L : F →ₗᵢ[ℝ] E)
    (a c b d : Finset (Rot E)) (H : Rot E) (v : Fin m → F) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  words : b ⊆ a
  ne : b.Nonempty
  cost : testFactor t^m*d.card ≤ 2^(3*t^535060)*b.card
  length : H ∈ D^(m*testLength t)
  holds : ∀ V ∈ b, ∀ Z ∈ c, ∀ Y : Rot E, Respects t L v Y →
    separation (V*Y*H⁻¹) Z ≤ resolution t (j+1) → Z ∈ d

theorem step_card {G m a b c d K : ℕ} (p : 0 < G) (before : G^m*c ≤ K*a)
    (x : a ≤ G*b) (y : G^2*d ≤ c) : G^(m+1)*d ≤ K*b := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = G^m*(G^2*d) := by ring
    _ ≤ G^m*c := Nat.mul_le_mul_left _ y
    _ ≤ K*a := before
    _ ≤ K*(G*b) := Nat.mul_le_mul_left _ x
    _ = _ := by ring

omit [FiniteDimensional ℝ F] in
theorem Surviving.advance [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : Surviving t j D L a c b d H v) (room : m < testCount t) (r : ‖x‖ = 1)
    (u : U ∈ D^testLength t) (e : ∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t)
    (sub : a' ⊆ b) (k : b.card ≤ testFactor t*a'.card) (hold : ∀ V ∈ a', Kept t L x V)
    (y : testFactor t^2*d'.card ≤ d.card) (z : ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d') :
    Surviving t j D L a c a' d' (H*U) (Fin.cons x v) := by
  refine ⟨?_,Subset.trans sub h.words,?_,step_card (testFactor_pos _) h.cost k y,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using r
    simpa only [Fin.cons_succ] using h.unit _
  · have p := (card_pos.mpr h.ne).trans_le k
    exact card_pos.mp (Nat.pos_of_mul_pos_left p)
  · rw [Nat.succ_mul,pow_add]
    exact mul_mem_mul h.length u
  intro V hv Z hz Y future near
  refine z Z (h.holds V (sub hv) Z hz (Y*U⁻¹) (future.prev room v e) ?_) ?_
  · rw [mul_inv_rev] at near
    simpa only [mul_assoc] using near
  have s := future 0
  rw [Fin.cons_zero] at s
  exact survives big dim (hold V hv) r (s.trans (tests_move big (Nat.sub_le _ _))) near

end Sketch
end BGT.Gap.Power.Rotations
