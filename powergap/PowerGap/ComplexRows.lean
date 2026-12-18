/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LaurentWords
public import PowerGap.CosineDegree

/-! Complex-valued functions of a real row space. The real and imaginary parts keep the same degree budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {I : Type} {W : Submodule ℝ (I → ℝ)} {m n : ℕ} {f g : I → ℂ}

structure Degree (W : Submodule ℝ (I → ℝ)) (n : ℕ) (f : I → ℂ) : Prop where
  re : (fun i => (f i).re) ∈ W^n
  im : (fun i => (f i).im) ∈ W^n

namespace Degree

theorem mono (a : Degree W m f) (one : (1 : I → ℝ) ∈ W) (l : m ≤ n) :
    Degree W n f :=
  ⟨row_power_mono one l a.re,row_power_mono one l a.im⟩

theorem add (a : Degree W n f) (b : Degree W n g) : Degree W n (fun i => f i+g i) :=
  ⟨(W^n).add_mem a.re b.re,(W^n).add_mem a.im b.im⟩

theorem sub (a : Degree W n f) (b : Degree W n g) : Degree W n (fun i => f i-g i) :=
  ⟨(W^n).sub_mem a.re b.re,(W^n).sub_mem a.im b.im⟩

theorem conjugate (a : Degree W n f) : Degree W n (fun i => conj (f i)) :=
  ⟨a.re,(W^n).neg_mem a.im⟩

theorem mul (a : Degree W m f) (b : Degree W n g) : Degree W (m+n) (fun i => f i*g i) := by
  constructor <;> simp only [Complex.mul_re,Complex.mul_im]
  · rw [pow_add]
    exact (W^m*W^n).sub_mem (Submodule.mul_mem_mul a.re b.re)
      (Submodule.mul_mem_mul a.im b.im)
  rw [pow_add]
  exact (W^m*W^n).add_mem (Submodule.mul_mem_mul a.re b.im)
    (Submodule.mul_mem_mul a.im b.re)

theorem scale (a : Degree W n f) (c : ℂ) : Degree W n (fun i => c * f i) := by
  constructor <;> simp only [Complex.mul_re,Complex.mul_im]
  · exact (W^n).sub_mem ((W^n).smul_mem c.re a.re) ((W^n).smul_mem c.im a.im)
  exact (W^n).add_mem ((W^n).smul_mem c.re a.im) ((W^n).smul_mem c.im a.re)

theorem const (c : ℂ) : Degree W 0 (fun _ => c) := by
  have h : Degree W 0 (fun _ => 1) := by
    rw [show (fun _ : I => (1:ℂ)) = (1 : I → ℂ) from rfl]
    constructor
    · rw [pow_zero]
      exact Submodule.one_le.mp le_rfl
    exact (W^0).zero_mem
  simpa only [mul_one] using h.scale c

theorem sum {A : Type} (s : Finset A) (f : A → I → ℂ)
    (h : ∀ j ∈ s, Degree W n (f j)) :
    Degree W n (fun i => ∑ j ∈ s, f j i) := by
  constructor
  · have v := (W^n).sum_mem (fun j hj => (h j hj).re)
    convert v using 1
    ext i
    rw [Complex.re_sum,Finset.sum_apply]
  have v := (W^n).sum_mem (fun j hj => (h j hj).im)
  convert v using 1
  ext i
  rw [Complex.im_sum,Finset.sum_apply]

theorem cancel {c : ℂ} (a : Degree W n (fun i => c*f i)) (ne : c ≠ 0) : Degree W n f := by
  simpa only [inv_mul_cancel_left₀ ne] using a.scale c⁻¹

end Degree

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
