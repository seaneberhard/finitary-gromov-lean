/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Energy

/-! Spectral cuts with a prescribed lower threshold and explicit rank control. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I D : Type} [Fintype D] {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {g θ ε τ : ℝ} {s : Finset I} {U : I → (E →L[ℝ] E)} {r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem eval_quad (d : Diagonal b S a) (x : E) :
    ⟪S x,x⟫ = ∑ i, a i * ⟪b i,x⟫^2 := by
  conv_lhs => lhs; rw [← b.sum_repr' x]
  simp only [map_sum,map_smul,d.eval,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ E] in
theorem norm_quad (b : OrthonormalBasis D ℝ E) (x : E) (θ : ℝ) :
    θ*‖x‖^2 = ∑ i, θ * ⟪b i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner,mul_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x,sq]

theorem high_quad {u : Finset D} (d : Diagonal b S a)
    (hi : ∀ i ∈ u, θ ≤ a i) (hx : x ∈ axis b u) :
    θ*‖x‖^2 ≤ ⟪S x,x⟫ := by
  classical
  rw [eval_quad d,norm_quad b]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ u
  · exact mul_le_mul_of_nonneg_right (hi i h) (sq_nonneg _)
  have f := inner_starProjection_left_eq_right (axis b u) (b i) x
  rw [axis_proj,ite_eq_right h,zero_smul,inner_zero_left,starProjection_eq_self_iff.mpr hx] at f
  simp [← f]

omit [FiniteDimensional ℝ E] in
theorem low_quad {u : Finset D} (d : Diagonal b S a)
    (lo : ∀ i ∉ u, a i ≤ θ) (hx : x ∈ (axis b u)ᗮ) :
    ⟪S x,x⟫ ≤ θ*‖x‖^2 := by
  rw [eval_quad d,norm_quad b]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ u
  · have f : ⟪b i,x⟫ = 0 := (mem_orthogonal _ _).mp hx _
      (subset_span ⟨(⟨i,h⟩:u),rfl⟩)
    simp [f]
  exact mul_le_mul_of_nonneg_right (lo i h) (sq_nonneg _)

theorem rayleigh_rank (hi : ∀ x ∈ P, (θ+g)*‖x‖^2 ≤ ⟪S x,x⟫)
    (lo : ∀ x ∈ Qᗮ, ⟪S x,x⟫ ≤ θ*‖x‖^2) (gp : 0 < g) :
    finrank ℝ P ≤ finrank ℝ Q := by
  have z : P ⊓ Qᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot]
    by_contra h
    have n : 0 < ‖x‖ := norm_pos_iff.mpr h
    exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right θ gp) (pow_pos n 2)).not_ge
      ((hi x hx.1).trans (lo x hx.2))
  have eq := finrank_sup_add_finrank_inf_eq P Qᗮ
  rw [z,finrank_bot] at eq
  have d := Submodule.finrank_le (P ⊔ Qᗮ)
  have e := finrank_add_finrank_orthogonal Q
  omega

def Below (S : E →L[ℝ] E) (Q : Submodule ℝ E) (θ : ℝ) :=
  ∀ x ∈ Qᗮ, ⟪S x,x⟫ ≤ θ*‖x‖^2

theorem Below.add_proj (q : Below S Q θ) (P : Submodule ℝ E) :
    Below (S + P.starProjection) (Q ⊔ P) θ := by
  intro x hx
  have v : x ∈ Pᗮ := (mem_orthogonal _ _).mpr fun y hy =>
    (mem_orthogonal _ _).mp hx y ((le_sup_right : P ≤ Q ⊔ P) hy)
  rw [add_apply,show P.starProjection x = 0 by rwa [starProjection_apply_eq_zero_iff],add_zero]
  exact q x ((mem_orthogonal _ _).mpr fun y hy => (mem_orthogonal _ _).mp hx y ((le_sup_left : Q ≤ Q ⊔ P) hy))

theorem Below.compress (q : Below S Q θ) (rank : finrank ℝ Q ≤ 2*r)
    (hard : Rigid s U r τ) (room : 3*r ≤ finrank ℝ E)
    (symm : S.toLinearMap.IsSymmetric)
    (moves : ∀ x ∈ s, ‖S * U x - U x * S‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ) :
    ∃ R : Submodule ℝ E, finrank ℝ R ≤ r ∧ Below S R (θ+(finrank ℝ E:ℝ)*g) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  have gap' := hard.cut d moves sep gp (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at gap' bound
  refine ⟨axis b u,?_,fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy⟩
  rw [axis_rank] at small ⊢
  omega

end Sketch
end BGT.Gap.Power.Rotations
