/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMirror

/-! Repeating every column over two dummy indices with reciprocal dimension normalization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

theorem duplicate [Nonempty D] (e : Z ≃ (D × D) × B)
    (T : A → B → ℝ) (U : A → Z → ℝ)
    (h : ∀ a j k b, U a (e.symm ((j,k),b)) = T a b / Fintype.card D) :
    mass U = mass T := by
  suffices pair U U = pair T T by rw [mass,this,mass]
  funext x y
  rw [pair,pair,← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,h,div_mul_div_comm,← sum_div,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul]
  field_simp


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
