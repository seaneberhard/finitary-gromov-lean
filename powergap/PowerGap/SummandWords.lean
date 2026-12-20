/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandLengths

/-! Word inclusions in the three symmetric envelopes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem diff (sym : D⁻¹ = D) (x : U ∈ D) (y : V ∈ D) : U⁻¹*V ∈ D^2 := by
  have v : U⁻¹ ∈ D⁻¹ := Finset.mem_inv.mpr ⟨U,x,rfl⟩
  rw [sym] at v
  rw [sq]
  exact mul_mem_mul v y

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem bracket (sym : D⁻¹ = D) (x : U ∈ D) (y : V ∈ D) :
    (V*U)⁻¹*(U*V) ∈ D^4 := by
  rw [show 4 = 2+2 from rfl,pow_add]
  exact mul_mem_mul (word_inv sym (by rw [sq];exact mul_mem_mul y x))
    (by rw [sq];exact mul_mem_mul x y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem orbit (one : 1 ∈ D) (sym : D⁻¹ = D) (w : W ∈ D)
    (x : U ∈ D) (y : V ∈ D) (le : 6 ≤ k) :
    (turn W U)⁻¹*turn W V ∈ D^k := by
  have s : ∀ X ∈ D, turn W X ∈ D^3 := fun _ u =>
    turn_word (m := 1) (n := 1) sym (by rwa [pow_one]) (by rwa [pow_one])
  refine pow_subset_pow_right one le ?_
  rw [show 6 = 3+3 from rfl,pow_add]
  exact mul_mem_mul (word_inv sym (s _ x)) (s _ y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem conjugates (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : j ≤ 2^(t^1164260)) (u : U ∈ D^j) (w : W ∈ D^4) :
    U⁻¹*W*U ∈ D^(2^(t^1164280)) := by
  refine pow_subset_pow_right one (grow big x) ?_
  rw [pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (word_inv sym u) w) u

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem access (big : 6000001 ≤ t) (one : 1 ∈ T)
    (left : ∀ j, ∀ V ∈ T^j, Commute J (op V)) :
    CoreAccess (T^horizon t) J (2^(t^1164300)) (2^(t^1164260))
      ((T^(2^(t^1163900)))^(2^(t^1164280))) := by
  intro j hj U u
  rw [← pow_mul,← pow_mul,← mul_assoc] at u
  refine ⟨left _ _ u,?_⟩
  intro k hk
  rw [one_mul] at hk
  have v := pow_mem_pow (n := k) u
  rw [← pow_mul] at v
  exact pow_subset_pow_right one
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hk).trans (length big)) v

end Summand

end Sketch
end BGT.Gap.Power.Rotations
