/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOne

/-! Row and column contributions at a nominated slot of the doubled matrix. -/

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


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}


def incident (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (B : Finset I) :=
  ∑ j ∈ B, charge b J K q T (B.erase j) i j

def faces (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) :=
  ∑ j ∈ S, pureCut q (S.erase j) T

theorem incident_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (B : Finset I) : 0 ≤ incident b J K q T i B :=
  sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _ _ _

theorem faces_pos (q : Finset D) (T : (I → D) → ℝ) (S : Finset I) : 0 ≤ faces q T S :=
  sum_nonneg fun _ _ => cut_nonneg _ _ _

theorem total_within [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (J K : E →L[ℝ] E) (q : Finset D) (T : (I → D) → ℝ) (i : S) (m : S.card ≤ H) (z : ℝ) :
    2*z*(∑ j ∈ univ.erase i, costAt b J K q T S i (.inl j)) ≤
      H*(4*pureCut q S T) + z^2*incident b J K q T i.val (S.erase i.val) := by
  have w := sum_le_sum fun j (hj : j ∈ univ.erase i) =>
    one_within b J K q T (mem_erase.mp hj).1 z
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at w
  have y := erase_val i (fun j => charge b J K q T ((S.erase i.val).erase j) i.val j)
  rw [y] at w
  have x := erase_small i ((Fintype.card_coe _).le.trans m)
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_right x
    (mul_nonneg (by norm_num) (cut_nonneg _ _ _))) le_rfl)

theorem total_across [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (q : Finset D) (T : (I → D) → ℝ) (i : S) :
    ∑ j, costAt b J K q T S i (.inr j) ≤ 2*(finrank ℝ E:ℝ)⁻¹*
      (faces q T S + S.card*pureCut q (S.erase i.val) T) := by
  have w := sum_le_sum (s := univ) fun j _ => one_across b s pos q T i j
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at w
  have y : ∑ j : S, pureCut q (S.erase j.val) T = faces q T S :=
    sum_attach S (fun j => pureCut q (S.erase j) T)
  rwa [y] at w

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
