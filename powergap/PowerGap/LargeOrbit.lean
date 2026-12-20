/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedOrbit

/-! A separated family of words and a net at a longer word length and finer resolution. -/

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

omit [FiniteDimensional ℝ E] in
theorem turn_word (sym : D⁻¹ = D) (w : W ∈ D^m) (u : U ∈ D^n) :
    turn W U ∈ D^(n+m+n) := by
  rw [turn,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul u w) (word_inv sym u)

structure LargeOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^1164650
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (fixedS t)
  net : Net (D^(32*orbitLength t q j)) (fixedFine t) c
  nonempty : 1 ∈ D → b.Nonempty

theorem length_mono (t q : ℕ) {z j : ℕ} (le : z ≤ j) :
    orbitLength t q z ≤ orbitLength t q j := by
  unfold orbitLength
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem Design.in_window (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    {r z : ℕ} (fee : 4900005 ≤ 1899995+1897999+r)
    (room : z+t^r ≤ t^1164650) {W : Rot E}
    (w : W ∈ (relatives s₀ R)^orbitLength t q z) (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) :
    ∃ j, z ≤ j ∧ j < z+t^r ∧ ∃ b c, LargeOrbit (relatives s₀ R) t q j b c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^1897999))*b.card ∧
      ∀ V ∈ b, tau (op W) ≤ tau (op V) := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨H,u⟩ := seed.cut big scale
  have ww : r ≤ 1164650 := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    (le_trans (Nat.le_add_left _ _) room)
  have el := scale.lo
  obtain ⟨j,zj,jw,a,c,g,f,hi⟩ := d.fixed_window p scale
    (k := 1897999) (by omega) (by rw [scale.split_eq]; unfold Rotations.splitAt; split <;> omega) (by decide) ww z room
  have r' := length_mono t q zj
  have l := jw.trans_le room
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y := u.fixed_orbit big scale g.apart n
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
