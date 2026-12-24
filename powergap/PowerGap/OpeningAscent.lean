/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeSecond
public import PowerGap.ArcPath
public import PowerGap.ArcRestart
public import PowerGap.AdaptiveWord
public import PowerGap.GapStep

/-! Amplify either sign of the initial trace on a common coarse mesh. -/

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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.arc_not_early (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ¬ NoStart t e ((relatives s₀ R)^openingSpan t q) J := by
  intro none
  let := Ready.nontrivial p
  obtain ⟨v,low,top,tight,j,step,b,c,o,card,y⟩ := d.second_advance scale p none
  have room : finrank ℝ E*t^1512199 ≤ finrank ℝ E*t^1512209 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  let P := forbidden J K Q
  have g : (Rotations.splitAt e)+(v+4) < e := by have := window_split scale.lo; omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (v+4) := by
    refine le_trans ?_ (score_precision_at g big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have idx := openIndex_range e
  obtain ⟨f,r,n,cost,z⟩ := arc_finish (r := openGain e v) (ℓ := openIndex e) p d
    (P := P) rfl o card (by omega) pp (by omega) y (by unfold openGain; omega)
  have h := observed_restart (s₁:=0) (ℓ := openIndex e-3) (by omega) p o
    (Sampling.stair_letters p d j) r n cost
    ((opening_budget big p.rank low le_rfl).trans room)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ openIndex e)])
  exact opening_conflict big (Ready.gap_rank (l := openIndex e) (n := t^763532) (q := q) scale p (by omega) none) (Ready.has_one p) step.le none h

theorem Design.after_opening (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^766440),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) W := by
  exact d.adaptive_word scale p (d.arc_not_early scale p)

theorem opening_windows_fit (big : 6000001 ≤ t) {w : ℕ} (lo : 766440 ≤ w) (hi : w < 766579) :
    t^766440+(2*623116+1)*t^w ≤ t^766579 := by
  have a := Nat.pow_le_pow_right (by omega : 0 < t) lo
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show w+1 ≤ 766579 from hi)
  rw [pow_succ'] at k
  refine le_trans ?_ ((Nat.mul_le_mul_right _ (by omega : 1500000 ≤ t)).trans k)
  omega


end Sketch
end BGT.Gap.Power.Rotations
