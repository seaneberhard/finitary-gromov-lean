/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Threshold

/-! Symmetric members of the approximate commutant are scalar with a controlled low-rank exception and a small norm error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule
open scoped RealInnerProductSpace

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem signed_diagonal_bound {ι : Type} [Fintype ι] (b c : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E) (a : ι → ℝ) (d : ∀ i, T (b i) = a i • c i)
    {ε : ℝ} (pos : 0 ≤ ε) (bound : ∀ i, |a i| ≤ ε) : ‖T‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ pos
  intro v
  have eq : T v = ∑ i, (⟪b i, v⟫ * a i) • c i := by
    calc
      T v = T (∑ i, ⟪b i, v⟫ • b i) := by rw [b.sum_repr']
      _ = _ := by simp only [map_sum,map_smul,d,smul_smul]
  have q : ‖T v‖^2 ≤ (ε * ‖v‖)^2 := by
    rw [← c.sum_sq_inner_right,mul_pow,← b.sum_sq_inner_right,Finset.mul_sum,eq]
    refine sum_le_sum fun i _ => ?_
    rw [c.orthonormal.inner_right_fintype (fun j => ⟪b j,v⟫ * a j),mul_pow,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
  exact le_of_sq_le_sq q (by positivity)

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]
  {b : OrthonormalBasis ι ℝ E} {D : E →L[ℝ] E} {a : ι → ℝ}
  {s : Finset I} {A : I → (E →L[ℝ] E)} {r : ℕ} {τ e g : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Diagonal.eval_le (d : Diagonal b D a) (k : ι) : |a k| ≤ ‖D‖ := by
  have h := D.le_opNorm (b k)
  rw [d.eval,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one,mul_one] at h
  exact h

theorem Diagonal.residual (d : Diagonal b D a) (z : Finset ι) (θ : ℝ)
    (p : 0 ≤ e) (small : ∀ i ∉ z, |a i - θ| ≤ e) :
    ‖(axis b z)ᗮ.starProjection * (D - θ • 1)‖ ≤ e := by
  classical
  apply signed_diagonal_bound b b _ (fun i => if i ∈ z then 0 else a i - θ) _ p
  · intro i
    split
    · rwa [abs_zero]
    · exact small i (by assumption)
  · intro i
    change (axis b z)ᗮ.starProjection (D (b i) - θ • b i) = _
    rw [d.eval,← sub_smul,map_smul,starProjection_orthogonal_val,axis_proj]
    split <;> simp

theorem Rigid.median (hard : Rigid s A r τ) (pos : 0 < r) (le : r ≤ finrank ℝ E)
    (symm : D.toLinearMap.IsSymmetric) (fixed : ∀ i ∈ s, ‖D * A i - A i * D‖ ≤ e)
    (p : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹ * e) ≤ τ) :
    ∃ (θ : ℝ) (P : Submodule ℝ E), |θ| ≤ ‖D‖ ∧ finrank ℝ P < 2*r ∧
      (∀ i ∈ s, ‖P.starProjection * A i - A i * P.starProjection‖ ≤
        (finrank ℝ E : ℝ)^2 * (g⁻¹ * e)) ∧
      ‖Pᗮ.starProjection * (D - θ • 1)‖ ≤ (finrank ℝ E : ℝ) * g := by
  obtain ⟨v,a,d⟩ := exists_diagonal symm
  have lim : r ≤ Fintype.card (Fin (finrank ℝ E)) := by simpa
  have fit' : (Fintype.card (Fin (finrank ℝ E)) : ℝ)^2 * (g⁻¹ * e) ≤ τ := by simpa
  obtain ⟨k,z,small,sep,bound⟩ :=
    window a pos lim p (fun _ hs => hard.cut d fixed hs p fit')
  refine ⟨a k,axis v z,d.eval_le k,by rwa [axis_rank],fun i hi => ?_,?_⟩
  · simpa using d.cut sep p (fixed i hi)
  · exact d.residual z (a k) (by positivity) (by simpa using bound)

end BGT.Gap.Power.Rotations
