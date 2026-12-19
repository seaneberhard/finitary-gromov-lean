/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSafe
public import PowerGap.WeightedWord
public import PowerGap.NetPlateau

/-! First-interval entropy plateau, before passing to later and finer resolutions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_width (big : 600001 ≤ t) : startRadius t ≤ (weak big).ρ 0 := by
  change (tower t 21783)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

theorem Ready.opening_word (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ relatives s₀ R, RawOpening t J W := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  apply SafeFamily.opening (Ready.safe_relatives p q) big arc p.units none (opening_width big)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, OpeningWord t v J W := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^64860)
  have mem (j : ℕ) (l : j ≤ testedLength t) : U^j ∈ (relatives s₀ R)^openingSpan t q := by
    have b := l.trans (tested_fit big q 0)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (pow_mem_pow hu)
  obtain ⟨k,km,v,g⟩ := weighted_word big p.scale p.units none (arcThreshold_pos big e).le
    (arcThreshold_small big (le_trans (by decide) scale.lo)) mem u.1 u.2
  exact ⟨U^k,pow_subset_pow_right (Ready.has_one p) (km.trans (tested_fit big q 0))
    (pow_mem_pow hu),v,g⟩

theorem Design.opening_window {v : ℕ} (vh : v ≤ 32415) (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ j < t^64860, ∃ a c : Finset (Rot E),
      Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (resolution t (j+1)) c ∧
      c.card ≤ 2^(finrank ℝ E*t^(256705-2*v))*a.card := by
  have u := Ready.gap_initial scale p none
  obtain ⟨j,_,step,a,c,g,f,y⟩ := d.variable_window p scale.lower
    (by omega : 535204 ≤ e+(256705-2*v)+64860) 0
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 64860 ≤ 87390))
  exact ⟨j,by simpa using step,a,c,g,f,y⟩

end Sketch
end BGT.Gap.Power.Rotations
