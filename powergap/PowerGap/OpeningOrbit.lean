/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningCuts
public import PowerGap.ThinImages
public import PowerGap.OpeningWindow
public import PowerGap.OpeningScores
public import PowerGap.ArcWindow
public import PowerGap.ArcFibres
public import PowerGap.ArcSample

/-! Use a phase-labelled mesh already in the opening window. -/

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

theorem opening_mesh_fit (lo : 1899995 ≤ e) :
    (Rotations.splitAt e+25)+(openIndex e+2)+(openIndex e+2) < e := by
  unfold Rotations.splitAt openIndex openDim
  split <;> omega

theorem Design.arc_opening (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 550016 ∧ 2*v+1899999 ≤ e+34 ∧ ∃ j < t^1101502, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  let := Ready.nontrivial p
  obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have idx := openIndex_range e
  have top := start.hi
  have room : 0+t^1101502 ≤ t^1164650 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1101502 ≤ 1164650)
  obtain ⟨j,_,step,a,c,g,f,hi⟩ := d.arc_window p scale
    (by unfold openPrice; omega : 4900005 ≤ e+(openPrice e v)+1101502)
    (by unfold openPrice; omega) 0 room (by simpa [gapSpan,openingSpan] using none :
      NoStart t e ((relatives s₀ R)^gapSpan t q (0+t^1101502)) J)
  have l : j < t^1101502 := by simpa using step
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z : W ∈ (relatives s₀ R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) (length_mono t q (Nat.zero_le j)) w
  have y : a.card ≤ 2^(finrank ℝ E*t^(openPrice e v))*b.card := by
    have len : t^(2*v) ≤ finrank ℝ E :=
      (Nat.pow_le_pow_right (by omega) (by omega : 2*v ≤ e)).trans scale.lower
    refine le_trans (Ready.mesh_count (l := openIndex e+2) (z := (openPrice e v-10)+4)
      p arc l.le none (opening_mesh_fit arc.lo) (by unfold openPrice; omega) (pow_pos (by omega) _) len z g n ?_) ?_
    · intro B F safe thin moved
      have u : finrank ℝ E ≤ t^(openDim e) := by
        unfold openDim
        rcases le_total 3000001 (max 1902149 (e+1)) with h|h
        · rw [min_eq_left h]; exact arc.max
        rw [min_eq_right h]
        exact arc.upto.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      obtain ⟨P,rank,cut⟩ := start.cut (e := e) big u
      exact SafeFamily.fixed_count lo start.hi safe big arc p.units none thin cut rank moved
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by unfold openPrice; omega))))
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨v,lo,start.hi,sharp,j,l,b,c,⟨step.trans_le room,?_,n.apart,f,fun _ => ne⟩,?_,?_⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    have v : 0 < orbitLength t q j := by unfold orbitLength; positivity
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) z (g.subset hU))
  · rw [two_mul,pow_add,mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _ y)
  have eq : tau (rotMean b) = tau (op W) := by
    rw [← mean_trace]
    exact (expect_congr rfl trace).trans (expect_const ne _)
  rw [eq]
  exact start.trace

end Sketch
end BGT.Gap.Power.Rotations
