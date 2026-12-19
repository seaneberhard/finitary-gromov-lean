/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapJoint
public import PowerGap.NetPlateau

/-! Charge the two counts at the same price. The longer interval is chosen after using the dimension lower bound. -/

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

variable {b₀ r₀ z w : ℕ}

theorem Design.filtered_window (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 511505+29810 ≤ 211479+211000+r)
    (fit : l+2 ≤ 29810) (lo : 20 ≤ l) (sharp : 211500+3*l ≤ e+3300)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q (z+t^r)) J)
    (room : z+t^r ≤ t^119040) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge l)))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have pay : 511505 ≤ e+gapCharge l+r := by unfold gapCharge; omega
  obtain ⟨H,u⟩ := seed.cut big scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale pay (by unfold gapCharge; omega)
    (by unfold gapCharge; omega) ((Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
      (le_trans (Nat.le_add_left _ _) room)) z room
  have r' := length_mono t q zj
  have step := jw.trans_le room
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y := d.gap_orbit scale p step.le jw.le fit lo sharp g none seed.2 u n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,b,c,⟨step,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

end Sketch
end BGT.Gap.Power.Rotations
