/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOwed

/-! A simultaneous bound for the charges at one index, with a saving at a harmonic index. -/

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

variable {β : ℝ}

def Fee (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) (r : ℝ) :=
  ∀ B, up (owed b J K q T i) B ≤ r*pureCut q B T

def HarmAt (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (T : (I → D) → ℝ) (i : I) :=
  ∀ (j : I), j ≠ i → ∀ v x, traceAt (colours b J K v) i j T x = 0

theorem cut_neg (q : Finset D) (S : Finset I) (T : (I → D) → ℝ) :
    pureCut q S (-T) = pureCut q S T := by
  simp only [pureCut,mass,area,energy,pair,table,layout,Pi.neg_apply,mul_neg,neg_mul,neg_neg]

theorem clip_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (compress (clipped w (colours b J K v)) i j T)) :
    Fee b J K q T i (4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  intro B
  by_cases h : i ∈ B
  · have z : up (owed b J K q T i) B = 0 :=
      sum_eq_zero fun j _ => by rw [owed,ite_eq_left (mem_insert_of_mem h)]
    rw [z]
    exact mul_nonneg (by positivity) (cut_nonneg _ _ _)
  let a : Vacant B := ⟨i,h⟩
  have v (k : UnitIndex J K) :
      ∑ j ∈ univ.erase a,
        pureCut q B (compress (clipped q (colours b J K k)) i j.val T) ≤
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B T := by
    apply le_trans _ (vacant_frame q B T a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
