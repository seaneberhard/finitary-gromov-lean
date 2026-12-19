/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRadial

/-! Control a real-linear combination of coefficients at complex arguments using both conjugate phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def dominated (f : ℕ → ℝ) (g : ℕ → ℂ) :=
  ∀ (c : ℕ → ℝ) (N : ℕ), |∑ j ∈ range N, c j * f j| ≤ ‖∑ j ∈ range N, (c j:ℂ) * g j‖

theorem split_parts (N : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    ∑ j ∈ range N, ((z^j).re:ℂ)*f j = (poly N f z+poly N f (conj z))/2 ∧
    Complex.I * (∑ j ∈ range N, ((z^j).im:ℂ)*f j) = (poly N f z-poly N f (conj z))/2 := by
  unfold poly
  rw [← sum_add_distrib,← sum_sub_distrib,sum_div,sum_div,mul_sum]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    rw [← map_pow,eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
    generalize z^i = v; apply Complex.ext <;> simp <;> ring
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow,eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  generalize z^i = v; apply Complex.ext <;> simp <;> ring

theorem dominated.bound {f : ℕ → ℝ} {g : ℕ → ℂ} (h : dominated f g) (N : ℕ) (z : ℂ) :
    ‖realPoly N f z‖ ≤ ‖poly N g z‖ + ‖poly N g (conj z)‖ := by
  have a := h (fun i => (z^i).re) N
  have b := h (fun i => (z^i).im) N
  obtain ⟨x,y⟩ := split_parts N z g
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [realPoly,poly,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  simp_rw [mul_comm (f _)]
  refine (add_le_add a b).trans ?_
  rw [x,← one_mul ‖∑ i ∈ range N, ((z^i).im:ℂ)*g i‖,← Complex.norm_I,← norm_mul,y,
    norm_div,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  change _ ≤ ‖poly N g z‖ + ‖poly N g (conj z)‖
  linarith only [norm_add_le (poly N g z) (poly N g (conj z)),norm_sub_le (poly N g z) (poly N g (conj z))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
