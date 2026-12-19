/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningOrbit
public import PowerGap.AdaptiveWord
public import PowerGap.GapStep

/-! The initial count supplies the word for the longer intervals. Only this word passes between the two counts. -/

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

theorem Design.not_early (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ¬ NoStart t e ((relatives s₀ R)^openingSpan t q) J := by
  intro none
  let := Ready.nontrivial p
  obtain ⟨v,low,top,tight,j,step,b,c,sub,ap,ne,net,card,y⟩ := d.opening_family scale p none
  have o : LargeOrbit (relatives s₀ R) t q j b c :=
    ⟨step.trans_le (Nat.pow_le_pow_right (by omega) (by decide)),sub,ap,net,fun _ => ne⟩
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 600001).trans (power_big big 300000 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have a : 40000*invPower t (2*v+300) ≤ invPower t (2*v)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have room : finrank ℝ E*t^218850 ≤ finrank ℝ E*t^218860 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t 190750 := Nat.cast_le.mpr
    (d.rank.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have prec := score_precision_at (by omega : 190750+(2*v+300) < e) big hv sz
  obtain ⟨f,r,n,cost,_,z⟩ := score_path_at (n := rounds t (openGain e v)) p d
    (by omega) (by omega) prec o y
    (invPower_gain big (by omega) (by norm_num)) (invPower_pos big 100) le_rfl g card
    (fun _ x => (opening_cost big p.rank low top x).trans room) (invPower_pos big _).le l a
  have idx := openIndex_range e
  have h := new_start (ℓ := openIndex e-3) (by omega) p d o r n cost
    ((opening_budget big p.rank low top le_rfl).trans room)
    (odds_threshold big (by unfold openGain; omega) z)
  exact opening_conflict big (Ready.gap_rank (l := openIndex e) (n := t^68000) (q := q) scale p (by omega) none) (Ready.has_one p) step.le none h

theorem Design.after_opening (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^108640),
      invPower t (openStart e) ≤ tau (op W) ∧ ShortTail (t^(powerLength t (finrank ℝ E))) J W := by
  exact d.adaptive_word scale p (d.not_early scale p)

theorem opening_windows_fit (big : 600001 ≤ t) {w : ℕ} (lo : 108640 ≤ w) (hi : w < 108880) :
    t^108640+(2*54442+1)*t^w ≤ t^108880 := by
  have a := Nat.pow_le_pow_right (by omega : 0 < t) lo
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show w+1 ≤ 108880 from hi)
  rw [pow_succ'] at k
  refine le_trans ?_ ((Nat.mul_le_mul_right _ (by omega : 120000 ≤ t)).trans k)
  omega


end Sketch
end BGT.Gap.Power.Rotations
