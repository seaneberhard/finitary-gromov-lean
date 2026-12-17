/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatTest

/-! A large eigenvalue of a positive operator of trace at most one is witnessed by a unit vector in a small almost invariant spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {g θ ε : ℝ} {A : I → Rot E} {s : Finset I}
  {ι : Type} [Fintype ι] {a : ι → ℝ} {m : ℕ}

structure Covariance (D : E →L[ℝ] E) : Prop where
  symm : D.toLinearMap.IsSymmetric
  positive : ∀ x, 0 ≤ ⟪D x,x⟫
  trace : ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
    ∑ i, ⟪D (b i),b i⟫ ≤ 1

theorem cut_top (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ m*θ)
    (nn : ∀ i, 0 ≤ a i) (trace : ∑ i, a i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ m ∧ Separated u a g ∧
      ∀ i ∉ u, a i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset ι := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ m*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, a i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)

theorem Covariance.peak (c : Covariance D) (p : 0 < θ) (gp : 0 < g)
    (pay : 1 ≤ m*θ) (fixed : Fixed s A D ε) (large : θ+(finrank ℝ E:ℝ)*g < ‖D‖) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ m ∧
      Fixed s A P.starProjection ((finrank ℝ E:ℝ)^2 * (g⁻¹*ε)) ∧
      ∃ y ∈ P, ‖y‖ = 1 ∧ θ+(finrank ℝ E:ℝ)*g < ⟪D y,y⟫ := by
  obtain ⟨b,a,d⟩ := exists_diagonal c.symm
  have e (i) : ⟪D (b i),b i⟫ = a i := by
    rw [d.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  have q (i) : 0 ≤ a i := (c.positive _).trans_eq (e i)
  have k := c.trace b
  simp only [e] at k
  obtain ⟨u,size,sep,lo⟩ := cut_top gp p pay q k
  rw [Fintype.card_fin] at lo
  refine ⟨axis b u,(axis_rank b u).le.trans size,fun i hi => ?_,?_⟩
  · have h := d.cut (X := op (A i)) sep gp (fixed i hi)
    rwa [Fintype.card_fin] at h
  have exists_i : ∃ i, θ+(finrank ℝ E:ℝ)*g < a i := by
    by_contra! h
    exact large.not_ge (diagonal_bound b b _ a d.eval (by positivity) (fun i => ⟨q i,h i⟩))
  obtain ⟨i,high⟩ := exists_i
  have hi : i ∈ u := by_contra fun z => high.not_ge (lo i z)
  exact ⟨b i,subset_span ⟨(⟨i,hi⟩:u),rfl⟩,b.orthonormal.norm_eq_one _,high.trans_eq (e i).symm⟩

end BGT.Gap.Power.Rotations
