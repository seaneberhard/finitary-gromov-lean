/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleKernel
public import PowerGap.OrderCenters

/-! Tensor geometric kernels at length linear in the order bound distinguish all selected centers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} [Fintype C] {x y z : C → ℂ} {M m L : ℕ}

def kernel (L m : ℕ) (z x : C → ℂ) : ℂ :=
  (∏ i, axis L (x i * conj (z i)))^m

theorem kernel_one (lp : 0 < L) (a : ∀ i, ‖x i‖ = 1) (m : ℕ) :
    kernel L m x x = 1 := by
  simp [kernel,self (a _),axis_one lp]

theorem kernel_bound (lp : 0 < L) (u : ∀ i, ‖z i‖ = 1) (a : ∀ i, ‖x i‖ = 1)
    (m : ℕ) : ‖kernel L m z x‖ ≤ 1 := by
  rw [kernel,norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    (product_bound _ (fun i => axis_bound lp (unit_mul (a i) (u i))) _)

theorem kernel_small (p : 0 < M) (u : ∀ i, ‖z i‖ = 1) (a : ∀ i, ‖x i‖ = 1)
    (h : Apart M x z) (m : ℕ) :
    ‖kernel (128*M) m z x‖ ≤ (1/2:ℝ)^m := by
  obtain ⟨i,hi⟩ := h
  have lp : 0 < 128*M := by positivity
  have e : ‖axis (128*M) (x i*conj (z i))‖ ≤ 1/2 := by
    apply axis_small lp (unit_mul (a i) (u i))
    rw [shift (u i)]
    push_cast
    linarith only [hi]
  rw [kernel,norm_pow,← mul_prod_erase _ _ (mem_univ i),norm_mul]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg _)
    (product_bound _ (fun j => axis_bound lp (unit_mul (a j) (u j))) _)).trans e) _

theorem kernel_lip (lp : 0 < L) (u : ∀ i, ‖z i‖ = 1)
    (a : ∀ i, ‖x i‖ = 1) (b : ∀ i, ‖y i‖ = 1)
    {d : ℝ} (h : ∀ i, ‖x i-y i‖ ≤ d) (m : ℕ) :
    ‖kernel L m z x - kernel L m z y‖ ≤ m * (Fintype.card C * (L*d)) := by
  let f := fun w : C → ℂ => fun i => axis L (w i*conj (z i))
  have s (i : C) : ‖f x i‖ ≤ 1 := axis_bound lp (unit_mul (a i) (u i))
  have t (i : C) : ‖f y i‖ ≤ 1 := axis_bound lp (unit_mul (b i) (u i))
  have e (i : C) : ‖f x i-f y i‖ ≤ L*d := by
    refine (axis_lip lp (unit_mul (a i) (u i)) (unit_mul (b i) (u i))).trans ?_
    rw [← sub_mul,norm_mul,Complex.norm_conj,u i,mul_one]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  refine (powers_lip (product_bound _ s univ) (product_bound _ t univ) m).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [card_univ] using product_lip _ _ s t e univ

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
