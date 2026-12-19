/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramAxes
public import PowerGap.GramLine
public import PowerGap.GramShorten

/-! The complementary restrictions of a scalar pair cancel against a harmonic array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

def colours (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (v : UnitIndex J K) (x y : D) := ⟪mat (unitTensor J K v) (b y),b x⟫

theorem block_entry (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∈ q) (c : y ∉ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal _ _).mp (h.left x a) _ (scalar_preserves s (h.right y c) (unit_line _ _ _ _))

theorem block_flip (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∉ q) (c : y ∈ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal' _ _).mp (full_line s (h.left y c) (unit_line _ _ _ _)) _ (h.right x a)

theorem on_block (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    gate q x * gate q y * colours b J K v x y = gate q x * colours b J K v x y := by
  by_cases z : x ∈ q
  · by_cases w : y ∈ q
    · simp [gate,z,w]
    simp [block_entry s h v z w]
  simp [gate,z]

theorem both_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    clipped q (colours b J K v) x y + clipped qᶜ (colours b J K v) x y =
      colours b J K v x y := by
  by_cases z : x ∈ q <;> by_cases w : y ∈ q
  · simp [clipped,gate,z,w]
  · simp [clipped,block_entry s h v z w]
  · simp [clipped,block_flip s h v z w]
  simp [clipped,gate,z,w]

omit [Fintype I] in
theorem cancel_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (i j : I) (T : (I → D) → ℝ)
    (harm : ∀ x, traceAt (colours b J K v) i j T x = 0) :
    compress (clipped q (colours b J K v)) i j T =
      -compress (clipped qᶜ (colours b J K v)) i j T := by
  funext x
  apply eq_neg_of_add_eq_zero_left
  simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,← add_div,traceAt,
    ← sum_add_distrib,← add_mul,both_blocks s h]
  exact div_eq_zero_iff.mpr (.inl (harm x))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
