/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignedError

/-! Every signed product is short. The bit cost comes entirely from a single net for the full word ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}

theorem batch_mem {A G : Type} [Monoid G] [DecidableEq G] {u : A → G} {p : Pool A}
    {d : Finset G} (short : ∀ a ∈ p.supp, u a ∈ d^m) (n : ℕ)
    {b : Batch A n} (hb : b ∈ (p.batch n).supp) : product u n b ∈ d^(n*m) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,Nat.succ_mul,pow_add]
    have b₀ : b ∈ (p.batch n).supp ×ˢ p.supp := hb
    exact mul_mem_mul (ih (mem_product.mp b₀).1) (short b.2 (mem_product.mp b₀).2)

omit [FiniteDimensional ℝ E] in
theorem signed_mem (sym : D⁻¹ = D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (x : X ∈ D)
    (a : Draw E) (ha : a ∈ (sample law).supp) : signed X a ∈ D^(4*q+1) := by
  have a₀ : a ∈ law.atoms ×ˢ fair.supp := ha
  have y : flip a X ∈ D^1 := by
    have w := word_inv sym (show X ∈ D^1 by simpa)
    unfold flip
    split
    · exact w
    · simpa
  rw [show 4*q+1 = 2*q+1+2*q by omega]
  exact turn_word sym y (short _ (mem_product.mp a₀).1)

def readout (f : Rot E → Rot E) (R : I → Rot E) (n : ℕ)
    (b : Batch (Draw E) n) (i : I) := f (product (signed (R i)) n b)

theorem record_net (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (letters : ∀ i ∈ s, R i ∈ D)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c) :
    ∃ f : Rot E → Rot E, ∀ b ∈ ((sample law).batch n).supp, ∀ i ∈ s,
      readout f R n b i ∈ c ∧
      ‖vector (product (signed (R i)) n b)-vector (readout f R n b i)‖^2 ≤ ε^2 := by
  obtain ⟨f,h⟩ := net.assign
  refine ⟨f,fun b hb i hi => ?_⟩
  have z := h _ (pow_subset_pow_right one space
    (batch_mem (signed_mem sym short (letters _ hi)) n hb))
  refine ⟨z.1,?_⟩
  rw [vector_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) z.2 2

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
