/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstMap

/-! A nearly fixed tensor has a flat complement after removing a small, nearly invariant output space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r : ℕ} {τ : ℝ}

theorem small_output (norm : ‖T‖ ≤ 1) (hard : Rigid s (fun i => op (U i)) r τ)
    (dim : 0 < finrank ℝ E) (room : 2*r ≤ finrank ℝ E)
    (fix : Fixed s U (marginal T) ε) (ok : 4*(finrank ℝ E : ℝ)^4*ε ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P < r ∧
      Fixed s U P.starProjection (4*(finrank ℝ E:ℝ)^4*ε) ∧
      √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection T)‖ ≤ 3/2 := by
  let d := finrank ℝ E
  let θ := 2/(d:ℝ)
  let g := (4*(d:ℝ)^2)⁻¹
  have p : (0:ℝ) < d := Nat.cast_pos.mpr dim
  have gp : 0 < g := by unfold g; positivity
  have tp : 0 < θ := by unfold θ; positivity
  have pay : 1 ≤ (↑(d-r:ℕ):ℝ)*θ := by
    rw [show θ = 2/(d:ℝ) by rfl,← mul_div_assoc,le_div_iff₀ p,one_mul]
    exact_mod_cast (show d ≤ (d-r)*2 by change 2*r ≤ d at room; omega)
  have c := marginal_cov norm
  obtain ⟨b,a,h⟩ := exists_diagonal c.symm
  have e (i) : ⟪marginal T (b i),b i⟫ = a i := by
    rw [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  have k := c.trace b
  simp only [e] at k
  obtain ⟨u,size,sep,lo⟩ := cut_top gp tp pay
    (fun i => (c.positive _).trans_eq (e i)) k
  rw [Fintype.card_fin] at lo
  have f : Fixed s U (axis b u).starProjection (4*(finrank ℝ E:ℝ)^4*ε) := by
    intro z hz
    have v := h.cut (X := op (U z)) sep gp (fix z hz)
    rw [Fintype.card_fin,show g = (4*(finrank ℝ E:ℝ)^2)⁻¹ from rfl,inv_inv] at v
    exact v.trans_eq (by ring)
  refine ⟨axis b u,?_,f,?_⟩
  · rcases hard _ (fun i hi => (f i hi).trans ok) with hr|hr
    · exact hr
    have w := axis_compl_rank b u
    rw [Fintype.card_fin] at w
    unfold d at size
    omega
  have low : Below (marginal T) (axis b u) (θ + (d:ℝ)*g) := fun _ hx => low_quad h lo hx
  refine (mul_le_mul_of_nonneg_left (first_flat (by positivity) low) (by positivity)).trans ?_
  change √(d:ℝ)*√(θ + (d:ℝ)*g) ≤ _
  rw [← Real.sqrt_mul p.le]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  unfold θ g
  field_simp
  linarith

theorem peel_move {V : I → Rot F} (norm : ‖T‖ ≤ 1) (hard : Rigid s (fun i => op (U i)) r τ)
    (dim : 0 < finrank ℝ E) (room : 2*r ≤ finrank ℝ E)
    (fix : ∀ i ∈ s, ‖T - congrIsometry (U i) (V i) T‖ ≤ ε)
    (ok : 8*(finrank ℝ E : ℝ)^4*ε ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P < r ∧
      Fixed s U P.starProjection (8*(finrank ℝ E:ℝ)^4*ε) ∧
      √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection T)‖ ≤ 3/2 ∧
      ∀ i ∈ s, ‖firstOp Pᗮ.starProjection T -
        congrIsometry (U i) (V i) (firstOp Pᗮ.starProjection T)‖ ≤
          (1 + 8*(finrank ℝ E:ℝ)^4)*ε := by
  have f : Fixed s U (marginal T) (2*ε) := fun i hi =>
    (marginal_comm norm _ (V i)).trans (mul_le_mul_of_nonneg_left (fix i hi) (by norm_num))
  have e : 4*(finrank ℝ E:ℝ)^4*(2*ε) = 8*(finrank ℝ E:ℝ)^4*ε := by ring
  obtain ⟨P,rk,w,a⟩ := small_output norm hard dim room f (e.le.trans ok)
  rw [e] at w
  refine ⟨P,rk,w,a,fun i hi => (first_displace _ _ _ _).trans ?_⟩
  rw [add_mul,one_mul,commError,opposite,norm_sub_rev (op (U i)*P.starProjection)]
  exact add_le_add (fix i hi) ((mul_le_of_le_one_right (norm_nonneg _) norm).trans (w i hi))

end Sketch
end BGT.Gap.Power.Rotations
