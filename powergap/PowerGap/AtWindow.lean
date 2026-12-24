/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedDirect
public import PowerGap.PulsePacking
public import PowerGap.TermOrbit
public import PowerGap.SmallInitial
public import PowerGap.LargeOrbit

/-! Separate the last orbit, using a supplementary argument in large dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

theorem final_split_square (e : ℕ) (lo : 1875299 ≤ e) :
    2*(Rotations.splitAt e)+54 ≤ e+1511845 := by
  rw [splitAt_eq]
  omega

theorem final_flat (e : ℕ) (hi : 2276000 ≤ e) :
    2*min 383015 (max 1700 ((e-1509599)/2)) = 766030 := by
  omega

theorem final_split_cost (e : ℕ) (lo : 2276000 ≤ e) :
    2*(Rotations.splitAt e)+766030+2 ≤ 2*e ∧
      2*(Rotations.splitAt e)+2 ≤ e+1511791 := by
  rw [splitAt_eq]
  constructor <;> omega

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 4512405 ≤ 2235000+1511845+r)
    (room : z+t^r ≤ t^766579) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^1511845))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have room0 : z+t^r ≤ t^766580 := room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ww : r ≤ 766580 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room0)
  have el := reserveLevel p scale
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 1511845) (by omega) (by rw [scale.split_eq]; exact final_split_square e el) (by decide) ww z room0
  have r' := length_mono t q zj
  have l := jw.trans_le room0
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y : a.card ≤ 2^(finrank ℝ E*t^1511845)*b.card := by
    by_cases top : e < 2276000
    · exact u.fixed_orbit big scale top g.apart n
    have light := seed.2
    have hi' := scale.hi
    have len : powerLength t (finrank ℝ E) = 766030 := by
      rw [powerLength,scale.log_eq]; exact final_flat e (le_of_not_gt top)
    rw [len] at light
    have size : TerminalSize t (finrank ℝ E) e (splitSize t (finrank ℝ E)) := by
      have b := final_split_cost e (le_of_not_gt top)
      rw [scale.split_eq]
      exact ⟨big,le_of_not_gt top,hi',scale.lower,scale.upto,p.dim,b.1,b.2⟩
    have span : j+t^765692 ≤ t^766580 := by
      have a := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 765692 ≤ 766579)
      have m : 2*t^766579 ≤ t^766580 := by
        rw [pow_succ' t 766579]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact d.terminal_orbit scale p ⟨pilot_scale p.scale,swift_law p.scale⟩ size span
      (pow_subset_pow_right (Ready.has_one p) r' w) light g.subset g.apart n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op W) ≤ tau (op V) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨j,zj,jw,b,c,⟨l,?_,n.apart,f,fun _ => ne⟩,?_,trace⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset hU))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

end Sketch
end BGT.Gap.Power.Rotations
