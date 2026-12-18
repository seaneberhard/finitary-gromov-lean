/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFees

/-! A large family of positively biased words, compared to one net at a longer word length and finer resolution. -/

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

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 600001 ≤ t}

omit [FiniteDimensional ℝ E] in
theorem turn_word (sym : D⁻¹ = D) (w : W ∈ D^m) (u : U ∈ D^n) :
    turn W U ∈ D^(n+m+n) := by
  rw [turn,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul u w) (word_inv sym u)

structure LargeOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^57140
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (intermediate t j)
  trace : ∀ V ∈ b, invPower t 18775 ≤ tau (op V)
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(2*(finrank ℝ E*t^242866))*b.card

theorem Design.large_orbit (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K) :
    ∃ j b c, LargeOrbit (relatives s₀ R) t q j b c := by
  let := Ready.nontrivial p
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨W,w,H,u⟩ := d.sparse scale p
  obtain ⟨j,l,a,c,g,f,hi⟩ := d.plateau p
  obtain ⟨z,sub,a₀,r₀⟩ := d.coarse_net scale p l.le g
  obtain ⟨b,n⟩ := rot_net (z.image (turn W))
    (show 0 ≤ intermediate t j from (dyadic_pos _ _).le)
  have v := u.orbit big (coarse_pos t e j) (coarse_fit big scale.hi j)
    ((inter_room big j).trans (le_max_left _ _)) a₀ n
  have r := (orbit_poly big q j 9600001 (by decide))
  refine ⟨j,b,c,l,?_,n.apart,?_,f,?_⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) w (g.subset (sub hU)))
  · intro V hv
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
    exact u.1
  have y : a.card ≤ 2^(finrank ℝ E*t^242866)*b.card := by
    refine (r₀.trans (Nat.mul_le_mul_left _ v)).trans ?_
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (fiber_loss big scale.lo scale.hi scale.lower))
  rw [two_mul,pow_add,mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left _ y)

theorem LargeOrbit.nonempty (h : LargeOrbit D t q j b c) (one : 1 ∈ D) : b.Nonempty := by
  have d := card_pos.mpr (h.net.nonempty ⟨1,one_mem_pow one⟩)
  by_contra z
  have e := h.cost
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,mul_zero] at e
  exact d.not_ge e

end Sketch
end BGT.Gap.Power.Rotations
