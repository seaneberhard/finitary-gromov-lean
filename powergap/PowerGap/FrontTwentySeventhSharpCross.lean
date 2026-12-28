/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassFinal

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A product formula for two Gram matrices of slices. -/

section
open Sketch

variable {U V : Type} [Fintype U] [Fintype V]

def sliceGram (x : U → V → ℝ) (r s : U) : ℝ := ∑ k, x r k * x s k

theorem slice_product (x y : U → V → ℝ) :
    ∑ r, ∑ s, sliceGram x r s * sliceGram y r s =
      ∑ k, ∑ l, (∑ r, x r k * y r l)^2 := by
  rw [← Fintype.sum_prod_type' (fun r s => sliceGram x r s * sliceGram y r s),
    ← Fintype.sum_prod_type' (fun k l => (∑ r, x r k * y r l)^2)]
  unfold sliceGram
  simp only [sq, sum_mul_sum]
  have u (r s : U) : ∑ k, ∑ l, x r k*x s k*(y r l*y s l) =
      ∑ q : V × V, x r q.1*x s q.1*(y r q.2*y s q.2) := by rw [Fintype.sum_prod_type]
  simp_rw [u]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem square_exchange {ι : Type} (S : Finset ι) (g : ι → U → U → ℝ) :
    ∑ i, ∑ j, (∑ e ∈ S, g e i j)^2 = ∑ e ∈ S, ∑ f ∈ S, ∑ i, ∑ j, g e i j*g f i j := by
  rw [← Fintype.sum_prod_type' (fun i j => (∑ e ∈ S, g e i j)^2)]
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
