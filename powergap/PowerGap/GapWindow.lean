/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DensityArc
public import PowerGap.PulsePacking
public import PowerGap.WindowPayments
public import PowerGap.SummandWindow
public import PowerGap.NetPlateau
public import PowerGap.ArcWindow
public import PowerGap.ArcFibres
public import PowerGap.ArcSample

/-! The filtered conjugacy window, paying once for a coarse mesh and once for its fibres. -/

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

variable {b₀ r₀ z w : ℕ}

theorem gap_window_room (low : 1512395 ≤ e) (h : ¬ 2234500 ≤ e)
    (sharp : 2*l ≤ min 510016 (max 2016 (min e 3000001-2234500+16))) :
    Rotations.splitAt e + 25 + (l+2)+(l+2) < e := by
  have a : 2*l ≤ 2016 := by omega
  clear sharp h
  rw [splitAt_eq]
  omega

theorem Ready.arc_generic_count (arc : ArcScale t e (finrank ℝ E)) (_small : l ≤ 1008)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (jw : j ≤ n) (dim : ((Rotations.splitAt e)+25)+(l+2)+(l+2) < e)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j)
    (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2)
    (rk : finrank ℝ H ≤ finrank ℝ E*t^(1511699-l))
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^((1511799-(l+l+l))+4+1))*b.card := by
  let := Ready.nontrivial p
  refine Ready.mesh_count p arc jw none dim (by omega) pos len z' g v ?_
  intro B F safe thin moved
  exact SafeFamily.projected safe big arc p.units none thin fit (by omega) (by omega)
    (by omega) (by omega) cut rk moved

theorem Ready.arc_gap_count (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557) (lo : 20 ≤ l)
    (sharp : 2*l ≤ min 510016 (max 2016 (min e 3000001-2234500+16))) (jw : j ≤ n)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (z' : W ∈ (relatives s₀ R)^orbitLength t q j) (u : SparseAd t e W H)
    (light : Disc.Light (t^(powerLength t (finrank ℝ E))) W)
    (g : Mesh J ((relatives s₀ R)^orbitLength t q j) a)
    (v : Mesh J (a.image (turn W)) b) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l))*b.card := by
  let := Ready.nontrivial p
  have rank := Ready.gap_rank scale p fit none
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  by_cases high : 2234500 ≤ e
  · have top := scale.hi
    obtain ⟨fund,par⟩ := ordinary_payment pilot big scale p.dim high lo (by omega) (by omega)
    exact Ready.high_gap p fund par (window_edge scale (by omega) (by omega))
      jw none z' (Disc.Light.allowance light) g v
  have len : t^(powerLength t (finrank ℝ E)) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega) ((powerLength_hi _ _).trans
      ((by decide : 766030 ≤ 1512395).trans scale.lo))).trans scale.lower
  refine le_trans (Ready.arc_generic_count arc (by omega) p fit lo jw (gap_window_room scale.lo high sharp) none z'
    (pow_pos (by omega) _) len u.2.2 (orbit_projected_rank big arc (by omega) fit sharp u) g v) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold gapCharge; omega))))

theorem Design.observed_gap_window (pilot : NestedScale t) (scale : BlockScale t (finrank ℝ E) e) (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 1512209+3 ≤ gapCharge l+r)
    (fit : l+2 ≤ 311557) (lo : 20 ≤ l) (sharp : 2*l ≤ min 510016 (max 2016 (min e 3000001-2234500+16)))
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q (z+t^r)) J)
    (room : z+t^r ≤ t^766580) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ s, WindowReserve (relatives s₀ R) t q j s ∧
    ∃ b c, ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge l+s)))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  have rp : 1 ≤ r := by unfold gapCharge at fee; omega
  obtain ⟨H,u⟩ := seed.cut big scale
  obtain ⟨j,zj,jw,s,res,a,c,g,f,hi⟩ := d.observed_window p scale fee
    (by unfold gapCharge; omega) rp z room none
  have r' := length_mono t q zj
  have step := jw.trans_le room
  obtain ⟨b,n⟩ := mesh_exists p.units (a.image (turn W))
  have z' : W ∈ (relatives s₀ R)^orbitLength t q j :=
    pow_subset_pow_right (Ready.has_one p) r' w
  have y := Ready.arc_gap_count pilot scale p fit lo sharp jw.le none z' u seed.2.1 g n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,s,res,b,c,⟨step,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  have y' : a.card ≤ 2^(finrank ℝ E*t^(gapCharge l+s))*b.card :=
    y.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y')

end Sketch
end BGT.Gap.Power.Rotations
