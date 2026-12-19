/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSafe
public import PowerGap.WeightedWord
public import PowerGap.FixedWindow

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
  change (tower t 39)⁻¹ ≤ widthAt (t^300000) 3 0
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big big _ (by decide))).trans ?_
  norm_num [widthAt]

theorem Ready.opening_word (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ relatives s₀ R, invPower t (openingAngle e+2) ≤ |tau (op W)| ∧ RawOpening t J W := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  apply SafeFamily.opening (Ready.safe_relatives p q) big arc p.units
    (Ready.common_family p (L := 2*orbitLength t q (t^90000)) le_rfl
      (by unfold orbitLength; positivity)) none (opening_width big)
    (Ready.gap_initial scale p none)
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

theorem Ready.balanced_start (p : Ready big i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q 0, ∃ v, openIndex e+2 ≤ v ∧ 2*v+211500 ≤ e+34 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  obtain ⟨U,hu,sharp,u⟩ := Ready.opening_word p scale none
  have room := opening_wide big q (by omega : 0 ≤ t^90000)
  have mem (j : ℕ) (l : j ≤ testedLength t) : U^j ∈ (relatives s₀ R)^openingSpan t q := by
    have b := l.trans (tested_fit big q 0)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (pow_mem_pow hu)
  have idx := openIndex_range e
  obtain ⟨k,km,v,cap,lo,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le
    (arcThreshold_small big (le_trans (by decide) scale.lo)) mem
    (by unfold openingAngle openIndex openDim; omega : openIndex e+2 ≤ openingAngle e+2) (by unfold openingAngle; omega) sharp u.2
  exact ⟨U^k,pow_subset_pow_right (Ready.has_one p) (km.trans (tested_fit big q 0))
    (pow_mem_pow hu),v,lo,(by unfold openingAngle at cap; omega),g⟩

theorem Design.opening_window {v : ℕ} (_vh : v ≤ 44265) (tight : 2*v+211500 ≤ e+34)
     (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (_none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ j < t^90000, ∃ a c : Finset (Rot E),
      Net ((relatives s₀ R)^orbitLength t q j) (fixedR t) a ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (fixedFine t) c ∧
      c.card ≤ 2^(finrank ℝ E*t^(openPrice e v))*a.card := by
  obtain ⟨j,_,step,a,c,g,f,y⟩ := d.fixed_window p scale
    (by have := openIndex_range e; unfold openPrice; omega : 511505 ≤ e+(openPrice e v)+90000)
    (by have := openIndex_range e; unfold openPrice; omega)
    (by have := openIndex_range e; unfold openPrice; omega) (by decide) 0
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 90000 ≤ 119040))
  exact ⟨j,by simpa using step,a,c,g,f,y⟩

end Sketch
end BGT.Gap.Power.Rotations
