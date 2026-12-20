/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanSelection

/-! A large family of words with high normalized trace on a prescribed weak block, with its final net and a common length budget. -/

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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem retain_loss (big : 6000001 ≤ t) {m n : ℕ}
    (le : (m:ℝ)*(invPower t 6425/4) ≤ n) : m ≤ 2^(t^535060)*n := by
  have p := power_pos big 6425
  rw [invPower,← mul_div_assoc,← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ p] at le
  have a : 4*power t 6425 ≤ tower t 535060 := by
    exact (power_gain big (by decide : 6425 < 6426) (by norm_num : (4:ℝ) ≤ 6000001)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  have b : (m:ℝ) ≤ tower t 535060*n := by
    linarith only [le,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)]
  unfold tower at b
  exact_mod_cast b

/-- A stronger bias and a smaller covering loss for the supplementary
Gaussian argument. These are separate hypotheses. -/
structure RichOrbit (D : Finset (Rot E)) (t q j : ℕ) (b c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b (intermediate t j)
  trace : ∀ V ∈ b, invPower t 6425 ≤ tau (op V)
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(2*t^535060)*b.card

structure PartOrbit (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E)) (t q j : ℕ)
    (a c : Finset (Rot E)) : Prop where
  step : j < t^64940
  words : a ⊆ D^(8*orbitLength t q j)
  apart : Apart a (intermediate t j)
  trace : ∀ V ∈ a, invPower t 6425/2 ≤ partTrace L V
  net : Net (D^(32*orbitLength t q j)) (resolution t (j+1)) c
  cost : c.card ≤ 2^(3*t^535060)*a.card

omit [Finite I] in
theorem PlaneTest.part_orbit (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (extra : ∃ j b c, RichOrbit (relatives s₀ R) t q j b c)
    (dim : t^293598 ≤ finrank ℝ F) : ∃ j a c, PartOrbit L (relatives s₀ R) t q j a c := by
  obtain ⟨j,b,c,e⟩ := extra
  obtain ⟨U,u,a,sub,y,v⟩ := d.many_parts L big dim e.trace
  let f := fun V => turn V U⁻¹
  have h₀ : ∀ V ∈ a, ∀ W ∈ a, V ≠ W → intermediate t j < separation (f V) (f W) := by
    intro V z W w ne
    unfold f
    rw [separation_turn]
    exact e.apart V (sub z) W (sub w) ne
  refine ⟨j,a.image f,c,e.step,?_,Apart.image h₀,?_,e.net,?_⟩
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    have amp : q ≤ orbitLength t q j := by
      have g := orbit_poly big q j 0 (by decide)
      rw [pow_zero,one_mul] at g
      omega
    have sym := relatives_inv s₀ R
    have k := turn_word sym (e.words (sub z)) (word_inv sym u)
    exact pow_subset_pow_right (d.one) (by omega) k
  · intro X x
    obtain ⟨V,z,rfl⟩ := mem_image.mp x
    exact v V z
  rw [Apart.card_image (dyadic_pos _ _).le h₀,show 3*t^535060 = 2*t^535060+t^535060 by omega,
    pow_add,mul_assoc]
  exact e.cost.trans (Nat.mul_le_mul_left _ (retain_loss big y))

theorem PartOrbit.nonempty {L : F →ₗᵢ[ℝ] E} (h : PartOrbit L D t q j a c) (one : 1 ∈ D) :
    a.Nonempty := by
  have d := card_pos.mpr (h.net.nonempty ⟨1,one_mem_pow one⟩)
  by_contra z
  have e := h.cost
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,mul_zero] at e
  exact d.not_ge e

end Sketch
end BGT.Gap.Power.Rotations
