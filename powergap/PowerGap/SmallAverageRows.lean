/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrthogonalRows
public import PowerGap.SparseProjection

/-! Large sets with small hereditary averages cannot centralize one another even approximately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable [Nontrivial E] {m : ℕ} {s a : Finset (Rot E)}

theorem SmallAverages.rows (h : SmallAverages m s point)
    (size : 2^(7*r)*m < s.card) :
    ∃ (u : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E),
      (∀ i, u i ∈ s) ∧ OrthogonalRows u w := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have cut (k : ℕ) (p : k ≤ r+1) : 2^(7*k)*m < s.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 7 p))) size
    obtain ⟨u,w,us,wh⟩ := ih (cut r (Nat.le_succ _))
    let P := Submodule.span ℝ (Set.range w)
    have dim : finrank ℝ P ≤ r := (finrank_range_le_card w).trans_eq (Fintype.card_fin _)
    obtain ⟨U,hU,p⟩ := h.project (fun i _ => (point_unit i).le) P
      (cut _ (dim.trans (Nat.le_succ _)))
    let z := Pᗮ.starProjection (point U)
    have zp : z ∈ Pᗮ := (Pᗮ.orthogonalProjectionOnto (point U)).prop
    have zl : ‖z‖ ≤ 1 := (Pᗮ.starProjection.le_opNorm (point U)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans_eq (point_unit U))
    have zc : ‖point U-z‖ ≤ 1/5 := by
      unfold z
      rw [starProjection_orthogonal_val,sub_sub_cancel]
      exact p
    have wo (i : Fin r) : ⟪w i,z⟫ = 0 :=
      (mem_orthogonal _ _).mp zp _ (subset_span ⟨i,rfl⟩)
    refine ⟨Fin.cons U u,Fin.cons z w,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hU
      | succ i => simpa only [Fin.cons_succ] using us i
    · intro i
      cases i using Fin.cases with
      | zero => exact zl
      | succ i => simpa only [Fin.cons_succ] using wh.unit i
    · intro i
      cases i using Fin.cases with
      | zero => exact zc
      | succ i => simpa only [Fin.cons_succ] using wh.close i
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [Fin.cons_zero,Fin.cons_succ]; exact (real_inner_comm (w j) z).trans (wo j)
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [Fin.cons_zero,Fin.cons_succ,wo]
        | succ j => rw [Fin.cons_succ,Fin.cons_succ,wh.perp i j (fun e => ne (congrArg Fin.succ e))]

theorem SmallAverages.conflict (h : SmallAverages m s point) (k : SmallAverages m a point)
    (hs : 2^(112*finrank ℝ E)*m < s.card) (ha : 2^(112*finrank ℝ E)*m < a.card)
    (comm : ∀ U ∈ s, ∀ V ∈ a, ce U V ≤ 1) : False := by
  rw [show 112*finrank ℝ E = 7*(16*finrank ℝ E) by ring] at hs ha
  obtain ⟨u,w,us,wh⟩ := h.rows hs
  obtain ⟨v,z,va,zh⟩ := k.rows ha
  refine wh.not_commuting zh ?_ (fun i j => comm _ (us i) _ (va j))
  have e : 10 * dR E < 16 * dR E := by linarith [dR_pos (E := E)]
  push_cast
  exact e

end Sketch
end BGT.Gap.Power.Rotations
