/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedDirect
public import PowerGap.OpeningOrbit
public import PowerGap.MeshReopen

/-! Run one preliminary interval with a chosen mean exponent and length offset. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

def windowPrice (χ v : ℕ) := χ+1511999-2*v

theorem Design.preliminary {χ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (w : W ∈ (relatives S R)^orbitLength t q n)
    (lo : openIndex e+2 ≤ v) (sharp : 2*v+1512399 ≤ e+34) (start : OpeningWord t v J W)
    (fit : n+t^763531 ≤ t^763532)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 735000 ≤ χ) (capχ : χ ≤ v)
    (fee : ∀ a : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (n+t^763531)) a →
      a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v-1)*t^763531)) :
    ∃ j < n+t^763531, ∃ b c : Finset (Rot E),
      ArcOrbit (relatives S R) t q j (forbidden J K Q) b c ∧
      (∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50) ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(windowPrice χ v)))*b.card ∧
      invPower t v ≤ |tau (rotMean b)| := by
  let := Ready.nontrivial p
  have high := Ready.gap_initial scale p none
  have top := start.hi
  have room := fit.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 763532 ≤ 766580))
  have span : gapSpan t q (n+t^763531) ≤ openingSpan t q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (length_mono _ _ fit))
  obtain ⟨j,zj,step,a,c,g,f,hi⟩ := d.telescope_mesh p scale
    (by unfold windowPrice; omega) n fee
    (Early.subset none (pow_subset_pow_right (Ready.has_one p) span))
  have l := step.trans_le fit
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z : W ∈ (relatives S R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) (length_mono t q zj) w
  have y : a.card ≤ 2^(finrank ℝ E*t^(windowPrice χ v))*b.card := by
    obtain ⟨fund,par⟩ := early_payment (pilot_scale p.scale) (range_two_law p.scale) (range_three_law p.scale) (range_four_law p.scale) (range_five_law p.scale) (range_six_law p.scale) (range_seven_law p.scale) big scale p.dim lo top sharp floor enough capχ
    have edge := opening_edge e
    exact Ready.high_gap p fund par (window_edge scale (by omega) edge)
      l.le none z (balanced_allowance (by omega : 3 ≤ t) start.squares) g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,step,b,c,⟨step.trans_le room,?_,n.apart,f,fun _ => ne⟩,n.low,?_,?_⟩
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
