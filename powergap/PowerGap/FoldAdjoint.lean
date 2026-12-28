/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldFamily
public import PowerGap.FoldHS

/-! Applying the short probes to the conjugation representation.
Only the original subproducts are used as words in the group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

open TensorProduct Digits
variable [FiniteDimensional ℝ E]

theorem adjoint_distance (U V : Rot E) : ud (adRot U) (adRot V) ≤ 2*ud U V := by
  unfold ud
  apply opNorm_le_bound _ (by positivity)
  intro z
  have h (T : E →L[ℝ] E) :
      ‖adRot U (vec T)-adRot V (vec T)‖ ≤ 2*ud U V*‖vec T‖ := by
    rw [ad_vec, ad_vec, act, act]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (vec (op V*T*op U⁻¹)) _).trans
    rw [← vec_sub, ← vec_sub, ← sub_mul, ← sub_mul, ← mul_sub, hs_right]
    apply (add_le_add (hs_l _ _) (hs_r _ _)).trans_eq
    rw [hs_left]
    change ud U V*‖vec T‖+‖vec T‖*ud U⁻¹ V⁻¹ = _
    rw [ud.inv]
    ring
  simpa only [vec_mat,ud,sub_apply,op_apply] using h (mat z)

theorem adjoint_error (h : ce U V ≤ δ) : ce (adRot U) (adRot V) ≤ 2*δ := by
  rw [ce, ← map_mul, ← map_mul]
  exact (adjoint_distance _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

def precision (d m p q k : ℕ) (δ ε : ℝ) :=
  (4/(p:ℝ) + 8*k*q*(m*(2*δ)+2*ε))*√(d:ℝ)

theorem detects [DecidableEq (Rot E)] {C : Finset (Rot E)}
    (pp : 0 < p) (qq : 0 < q) (one : 1 ∈ C) (dp : 0 ≤ δ)
    (small : ∀ Y ∈ C, ∀ Z ∈ C, ce Y Z ≤ δ)
    (price : allowance (finrank ℝ E ^ 2) C.card p q k (2*δ) ≤ 1/4)
    (fit : precision (finrank ℝ E) C.card p q k δ ε ≤ b) :
    ∃ P ⊆ C^C.card, P.card ≤ k ∧ Detects P C ε b := by
  rw [sq, ← finrank_tensorProduct] at price
  obtain ⟨P,sub,c,f⟩ := probes (rep := adRot) pp qq one (by positivity : 0 ≤ 2*δ)
    (fun Y y Z z => adjoint_error (small Y y Z z)) price
  refine ⟨P,sub,c,?_⟩
  intro X h Y y
  have near (W : Rot E) (w : W ∈ P) :
      ‖op (adRot W) (vec (op X))-vec (op X)‖ ≤ √(finrank ℝ E:ℝ)*ε := by
    rw [op_apply, ad_vec,← vec_sub]
    have e := h W w
    rw [ce,ud,map_mul,map_mul] at e
    exact vec_small ((probe_comm_eq X W).trans_le e)
  have t := f (vec (op X)) _ near Y y
  rw [op_apply, ad_vec, ← vec_sub] at t
  rw [ce, ud, map_mul, map_mul, ← probe_comm_eq]
  apply ((norm_lt_vec _).trans t).trans
  have xm := vec_small (norm_op X)
  rw [mul_one] at xm
  refine le_trans ?_ fit
  unfold precision
  calc
    _ = (4/(p:ℝ) + 8*k*q*(C.card*(2*δ)))*‖vec (op X)‖ +
        8*k*q*(2*ε)*√(finrank ℝ E:ℝ) := by ring
    _ ≤ (4/(p:ℝ) + 8*k*q*(C.card*(2*δ)))*√(finrank ℝ E:ℝ) +
        8*k*q*(2*ε)*√(finrank ℝ E:ℝ) := add_le_add
          (mul_le_mul_of_nonneg_left xm (by positivity)) le_rfl
    _ = _ := by ring

end BGT.Gap.Power.Rotations.ShortProbes
