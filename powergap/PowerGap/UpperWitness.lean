/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedSize

/-! An oversized positive operator produces a unit vector in a low-rank subspace whose projection almost commutes with the same rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Type} {s : Finset I} {U : I → Rot E} {D : E →L[ℝ] E}
  {θ ε g : ℝ}

theorem upper_cost {J : Type} [Fintype J] {b : OrthonormalBasis J ℝ E}
    {a : J → ℝ} {u : Finset J} (d : Diagonal b D a)
    (p : 0 ≤ θ) (above : ∀ i ∈ u, θ ≤ a i) :
    (finrank ℝ (axis b u):ℝ)*θ^2 ≤ ‖vec D‖^2 := by
  rw [axis_rank,vec_norm b]
  calc
    _ = ∑ _i ∈ u, θ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ u, ‖D (b i)‖^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [d.eval,norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs]
      exact pow_le_pow_left₀ p (above i hi) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem upper_witness (symm : D.toLinearMap.IsSymmetric)
    (nn : ∀ x, 0 ≤ ⟪D x,x⟫) (fixed : Fixed s U D ε)
    (p : 0 < g) (b : 0 ≤ θ) (large : θ+(finrank ℝ E:ℝ)*g < ‖D‖) :
    ∃ (Q : Submodule ℝ E) (x : E), (finrank ℝ Q:ℝ)*θ^2 ≤ ‖vec D‖^2 ∧
      Fixed s U Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*ε)) ∧
      x ∈ Q ∧ ‖x‖ = 1 ∧ θ < ⟪D x,x⟫ := by
  classical
  obtain ⟨v,a,d⟩ := exists_diagonal symm
  obtain ⟨c,cp,cb,gap⟩ := empty_bin (fun i => a i-θ) p
  rw [Fintype.card_fin] at cb
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+c < a i}
  have above (i) (hi : i ∈ u) : θ+c+g ≤ a i := by
    have z := (mem_filter.mp hi).2
    rcases gap i with l|l <;> linarith
  have sep : Separated u a g := by
    intro i hi j hj
    have l : a j ≤ θ+c := le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_trans (by linarith only [above i hi,l] : g ≤ a i - a j) (le_abs_self _)
  have eq (i) : ⟪D (v i),v i⟫ = a i := by
    rw [d.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
      v.orthonormal.norm_eq_one,one_pow,mul_one]
  obtain ⟨i,hi⟩ : u.Nonempty := by
    by_contra no
    refine large.not_ge (diagonal_bound v v D a d.eval (by positivity) fun i => ⟨?_,?_⟩)
    · rw [← eq]
      exact nn _
    · exact le_of_not_gt fun h => no ⟨i,mem_filter.mpr
        ⟨mem_univ _,lt_of_le_of_lt (add_le_add le_rfl cb) h⟩⟩
  refine ⟨axis v u,v i,upper_cost d b (fun j hj => by linarith only [above j hj,cp,p]),
    ?_,subset_span ⟨(⟨i,hi⟩:u),rfl⟩,v.orthonormal.norm_eq_one _,?_⟩
  · intro j hj
    have cut := d.cut sep p (fixed j hj)
    rw [Fintype.card_fin] at cut
    exact cut
  · rw [eq]
    linarith only [above i hi,cp,p]

end Sketch
end BGT.Gap.Power.Rotations
