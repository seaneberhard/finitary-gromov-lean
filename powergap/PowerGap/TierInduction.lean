/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierStep

/-! Iterate the order increase. At exponent N the previous test exponent is at most N/2+1. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

theorem tier_induction (a : Ready big i h s U J K) (prep : Prepared b a)
    {N : ℕ} (ok : N ≤ powerLength t (finrank ℝ E)+20) (p : 0 ≤ ε)
    (cost : (tower t 700000)^N*ε ≤ blockTrack t i h*tower t 1164960) :
    Reject b s U J K (t^N) ε := by
  have w := tower_one t 700000
  have tp : 0 < t := by omega
  induction N using Nat.strong_induction_on generalizing ε with
  | ind N ih =>
    intro I F _ _ _ _ _ c ord T norm flat harm
    by_cases lo : N ≤ 65
    · obtain ⟨V,hV,z⟩ := no_flat b c a (ord.trans
        (Nat.pow_le_pow_right tp (by omega))) norm flat harm
      exact ⟨V,hV,lt_of_le_of_lt ((le_mul_of_one_le_left p (one_le_pow₀ w)).trans cost) z⟩
    have small : N/2+1 < N := by omega
    have cap : (tower t 700000)^(N/2+1)*(tower t 700000*ε) ≤ blockTrack t i h*tower t 1164960 := by
      rw [← mul_assoc,← pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w small) p).trans cost
    have v := mul_nonneg (zero_le_one.trans w) p
    have prev : Reject b s U J K (t^(N/2+1)) (tower t 700000*ε) :=
      ih _ small (small.le.trans ok) v cap
    have lim := powerLength_hi t (finrank ℝ E)
    have tier : Tier b a (N/2) ε :=
      ⟨by omega,by omega,tier_room big a.rank ok,p,
        (le_mul_of_one_le_left v (one_le_pow₀ w)).trans cap,prev⟩
    exact tier_step b c a prep tier ok ord norm flat harm

theorem tier_flat (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      blockTrack t i h*tower t 1164959 < 2*‖T-rotateFirst b c V T‖ := by
  have m := powerLength_hi t (finrank ℝ E)
  have p := (block_δ big i).le.trans (block_base big i h)
  have cost : (tower t 700000)^(powerLength t (finrank ℝ E)+20)*
      (blockTrack t i h*tower t 1164959) ≤ blockTrack t i h*tower t 1164960 := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p
    have cap : (tower t 700000)^(powerLength t (finrank ℝ E)+20) ≤ tower t 1164959 :=
      tower_raise big (by decide) (by omega)
    exact (mul_le_mul_of_nonneg_right cap (tower_pos t _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  exact tier_induction b a prep le_rfl (mul_nonneg p (tower_pos _ _).le) cost c ord norm flat harm

end Sketch
end BGT.Gap.Power.Rotations
