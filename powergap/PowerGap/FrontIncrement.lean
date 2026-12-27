/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldCase

/-! The rank selection argument of Growth.Sieve.Flexible.rank_step, specialized below to field projections. Adapted from FlexRank.lean (23 December 2026). -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

/-- At round i+1, a larger invariant projection would have to fit the
same dimension cap as every other permitted extension. -/
theorem rank_increment {A : Type} (allowed : ℕ → A → Prop) (rank : A → ℕ)
    (B N : ℕ) (pos : 0 < N) (bound : ∀ i ≤ N, ∀ a, allowed i a → rank a ≤ B)
    (seed : ∃ a, allowed 0 a) :
    ∃ i < N, ∃ a, allowed i a ∧
      ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B := by
  by_contra bad
  have chain : ∀ i, i ≤ N → ∃ a, allowed i a ∧ i * (B+1) ≤ N * rank a := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨a,ha⟩ := seed
      exact ⟨a, ha, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a,ha,h⟩ := ih (by omega)
      have fail : ¬ ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B :=
        fun good => bad ⟨i,hi,a,ha,good⟩
      obtain ⟨b,hb,r,add,w⟩ : ∃ b, allowed (i+1) b ∧
          ∃ r, rank a + r ≤ rank b ∧ B < N*r := by
        push Not at fail
        exact fail
      refine ⟨b,hb,?_⟩
      have q := Nat.mul_le_mul_left N add
      rw [Nat.mul_add] at q
      rw [Nat.succ_mul]
      omega
  obtain ⟨a,ha,h⟩ := chain N le_rfl
  have q := Nat.mul_le_mul_left N (bound N le_rfl a ha)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end Front
end BGT.Gap.Power.Rotations
