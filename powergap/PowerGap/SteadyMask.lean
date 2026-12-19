/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramHarmonic

/-! Restrict the distinguished index at no loss in the complementary trace. -/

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

def slotGate (w : Finset D) (i : I) (T : (I → D) → ℝ) (x : I → D) :=
  gate w (x i)*T x

omit [Fintype I] in
theorem mask_trace (w : Finset D) (M : D → D → ℝ) {j : I} (hj : j ≠ i) :
    compress (clipped w M) i j T = compress (clipped w M) i j (slotGate w i T) := by
  ext x
  change traceAt _ _ _ _ _ / _ = traceAt _ _ _ _ _ / _
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  by_cases h : a ∈ w <;> simp [slotGate,clipped,gate,h,Function.update_of_ne hj.symm]

theorem substitute_fee (W : (I → D) → ℝ) [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (compress (clipped w (colours b J K v)) i j W)) :
    ∀ B, up (owed b J K q T i) B ≤ 4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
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
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
    apply le_trans _ (vacant_frame q B W a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))


theorem masked_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) (B : Finset I) :
    up (owed b J K q T i) B ≤
      4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B (slotGate qᶜ i T) := by
  rw [add_mul]
  refine substitute_fee _ s pos qᶜ (fun v => clip_area b s pos v qᶜ) ?_ B
  intro j hj S v
  rw [cancel_blocks s h v i j T (g j hj v),cut_neg,mask_trace qᶜ _ hj]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
