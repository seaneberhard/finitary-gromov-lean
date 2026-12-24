/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConvexPacking
public import PowerGap.LatePacking

/-! Four different reserves for the last selection. A higher density
at the start gives a stronger lower bound at the stopping block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w l i j p q u : ℕ} {g : ℕ → ℕ} {a : Schedule n h r w}

def ReserveExpansion (B B₁ B₂ M N N₁ N₂ : ℕ) (a : Schedule n h r w) (l u j : ℕ) (g : ℕ → ℕ) (p c m : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E ≤ n → finrank ℝ E ≤ m → i < j → h ≤ 32*n*finrank ℝ E →
    Dense n h (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    (i + M < j ∨ i + N₂ < j ∧ B₂ ≤ 32*n*finrank ℝ E ∧
      Dense n B₂ (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) ∨
      i + N < j ∧ B ≤ 32*n*finrank ℝ E ∧
      Dense n B (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) ∨
      i + N₁ < j ∧ B₁ ≤ 32*n*finrank ℝ E ∧
      Dense n B₁ (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i))) →
    ¬ ConvexSplit a l u g i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^c < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

def enriched (a : Schedule n h r w) {b : ℕ} (raise : h ≤ b) : Schedule n b r w :=
  { a with
    hp := a.hp.trans_le raise
    room := a.room.trans (Nat.mul_le_mul_left _ raise) }

variable {M N N₁ N₂ c m b b₁ b₂ v : ℕ}

theorem ReserveExpansion.early (test : ReserveExpansion b b₁ b₂ M N N₁ N₂ a l u j g p c m) :
    ConvexExpansion a l u (j-M) g p c m := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  exact test i s U pos dim cap (by omega) money dens mass (Or.inl (by omega)) stop

theorem ReserveExpansion.near (test : ReserveExpansion b b₁ b₂ M N N₁ N₂ a l u j g p c m)
    (raise : h ≤ b₂) (less : v ≤ m) :
    ConvexExpansion (enriched a raise) l u (j-N₂) g p c v := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  refine test i s U pos dim (cap.trans less) (by omega) (raise.trans money) ?_ ?_
    (Or.inr (Or.inl ⟨by omega,money,dens⟩)) ?_
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.mul_le_mul_left (n*finrank ℝ E+n*(finrank ℝ E-finrank ℝ E)) raise)).trans dens
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.pow_le_pow_left raise 2)).trans mass
  · rintro ⟨t,sub,cheap,rest⟩
    refine stop ⟨t,sub,cheap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),rest⟩
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ raise))

theorem ReserveExpansion.small (test : ReserveExpansion b b₁ b₂ M N N₁ N₂ a l u j g p c m)
    (raise : h ≤ b) (less : v ≤ m) :
    ConvexExpansion (enriched a raise) l u (j-N) g p c v := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  refine test i s U pos dim (cap.trans less) (by omega) (raise.trans money) ?_ ?_
    (Or.inr (Or.inr (Or.inl ⟨by omega,money,dens⟩))) ?_
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.mul_le_mul_left (n*finrank ℝ E+n*(finrank ℝ E-finrank ℝ E)) raise)).trans dens
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.pow_le_pow_left raise 2)).trans mass
  · rintro ⟨t,sub,cheap,rest⟩
    refine stop ⟨t,sub,cheap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),rest⟩
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ raise))

theorem ReserveExpansion.smallest (test : ReserveExpansion b b₁ b₂ M N N₁ N₂ a l u j g p c m)
    (raise : h ≤ b₁) (less : v ≤ m) :
    ConvexExpansion (enriched a raise) l u (j-N₁) g p c v := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  refine test i s U pos dim (cap.trans less) (by omega) (raise.trans money) ?_ ?_
    (Or.inr (Or.inr (Or.inr ⟨by omega,money,dens⟩))) ?_
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.mul_le_mul_left (n*finrank ℝ E+n*(finrank ℝ E-finrank ℝ E)) raise)).trans dens
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.pow_le_pow_left raise 2)).trans mass
  · rintro ⟨t,sub,cheap,rest⟩
    refine stop ⟨t,sub,cheap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),rest⟩
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ raise))

end Sketch
end BGT.Gap.Power.Rotations
