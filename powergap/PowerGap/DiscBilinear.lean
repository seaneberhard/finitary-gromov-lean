/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRadial
public import PowerGap.DiscFactors

/-! Rectangles of scalar products have bounded radial first moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}

theorem coord_energy (a : m ≤ N) (l : m ≤ 2^h) (f : ℕ → ℝ)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly m f (z₀ k)‖^2 ≤
      ((h:ℝ)+1)^2*((N:ℝ)*∑ i ∈ range m, (f i)^2) := by
  obtain ⟨A,c,u⟩ := radial_energy a l f
  exact (sum_le_sum fun k hk => (u k hk).2 _ (w k hk)).trans c

omit [FiniteDimensional ℝ E] in
theorem vector_energy {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (a : m ≤ N) (l : m ≤ 2^h) {v : ℕ → E} (p : ∀ j, ‖v j‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ∑ t, ‖realPoly m (fun i => ⟪e t,v i⟫) (z₀ k)‖^2 ≤
      ((h:ℝ)+1)^2*((N:ℝ)*m) := by
  rw [sum_comm]
  refine (sum_le_sum fun t _ => coord_energy a l (fun i => ⟪e t,v i⟫) w).trans ?_
  rw [← mul_sum,← mul_sum,sum_comm]
  simp only [e.sum_sq_inner_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using sum_le_sum (s := range m) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (p i) 2)

def hankelSq (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, (f (i+j) : ℂ) * z^(i+j)

omit [FiniteDimensional ℝ E] in
theorem rect_decomp {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {v u : ℕ → E} {f : ℕ → ℝ} (p : ∀ i j, f (i+j) = ⟪v i,u j⟫) (m : ℕ) (z : ℂ) :
    hankelSq m f z = ∑ t, realPoly m (fun i => ⟪e t,v i⟫) z *
      realPoly m (fun j => ⟪e t,u j⟫) z := by
  simp only [hankelSq,realPoly,poly,sum_mul_sum,p]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun j _ => ?_
  rw [← e.sum_inner_mul_inner,Complex.ofReal_sum,sum_mul,pow_add]
  refine sum_congr rfl fun t _ => ?_
  rw [real_inner_comm (v i),Complex.ofReal_mul]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations
