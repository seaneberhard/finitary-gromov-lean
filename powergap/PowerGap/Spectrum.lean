/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Axis

/-! Passing from a commutator estimate on a self-adjoint matrix to Lipschitz functions of its spectrum, including sharp cuts across a gap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule
open scoped RealInnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D X F : E →L[ℝ] E} {b : OrthonormalBasis ι ℝ E}
  {a c : ι → ℝ} {e g k : ℝ} {s : Finset ι}

structure Diagonal (b : OrthonormalBasis ι ℝ E) (D : E →L[ℝ] E) (a : ι → ℝ) : Prop where
  symm : D.toLinearMap.IsSymmetric
  eval : ∀ i, D (b i) = a i • b i

theorem exists_diagonal [FiniteDimensional ℝ E] (h : D.toLinearMap.IsSymmetric) :
    ∃ (u : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (v : Fin (finrank ℝ E) → ℝ),
      Diagonal u D v :=
  ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,h,fun i => h.apply_eigenvectorBasis rfl i⟩

theorem Diagonal.entry (d : Diagonal b D a) (Y : E →L[ℝ] E) (i j : ι) :
    ⟪b i, (D * Y - Y * D) (b j)⟫ = (a i - a j) * ⟪b i, Y (b j)⟫ := by
  have l : ⟪b i,D (Y (b j))⟫ = ⟪D (b i),Y (b j)⟫ := (d.symm _ _).symm
  change ⟪b i,D (Y (b j)) - Y (D (b j))⟫ = _
  rw [inner_sub_right,l,d.eval,d.eval,map_smul,real_inner_smul_left,real_inner_smul_right,sub_mul]

theorem Diagonal.functional (d : Diagonal b D a) (f : Diagonal b F c) (kp : 0 ≤ k)
    (lip : ∀ i j, |c i - c j| ≤ k * |a i - a j|)
    (h : ‖D * X - X * D‖ ≤ e) :
    ‖F * X - X * F‖ ≤ (Fintype.card ι : ℝ)^2 * (k * e) := by
  have ep := (norm_nonneg _).trans h
  apply entry_bound b _ (by positivity)
  intro i j
  have w := (entry_le b _ i j).trans h
  rw [d.entry,abs_mul] at w
  rw [f.entry,abs_mul]
  refine (mul_le_mul_of_nonneg_right (lip i j) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left w kp

def Separated (s : Finset ι) (a : ι → ℝ) (g : ℝ) :=
  ∀ i ∈ s, ∀ j ∉ s, g ≤ |a i - a j|

omit [Fintype ι] in
theorem Separated.lip [DecidableEq ι] (sep : Separated s a g) (p : 0 < g) (i j : ι) :
    |(if i ∈ s then (1:ℝ) else 0) - (if j ∈ s then 1 else 0)| ≤ g⁻¹ * |a i-a j| := by
  by_cases u : i ∈ s <;> by_cases v : j ∈ s
  · simp only [u,v,ite_true,sub_self,abs_zero]; positivity
  · simp only [u,v,ite_false,ite_true,sub_zero,abs_one]
    exact (inv_mul_cancel₀ p.ne').ge.trans (mul_le_mul_of_nonneg_left (sep i u j v) (by positivity))
  · simp only [u,v,ite_false,ite_true,zero_sub,abs_neg,abs_one]
    rw [abs_sub_comm]
    exact (inv_mul_cancel₀ p.ne').ge.trans (mul_le_mul_of_nonneg_left (sep j v i u) (by positivity))
  · simp only [u,v,ite_false,sub_self,abs_zero]; positivity

theorem Diagonal.cut [FiniteDimensional ℝ E] (d : Diagonal b D a)
    (sep : Separated s a g) (p : 0 < g) (h : ‖D * X - X * D‖ ≤ e) :
    ‖(axis b s).starProjection * X - X * (axis b s).starProjection‖ ≤
      (Fintype.card ι : ℝ)^2 * (g⁻¹ * e) := by
  classical
  exact d.functional ⟨(axis b s).starProjection_isSymmetric,axis_proj b s⟩
    (inv_nonneg.mpr p.le) (sep.lip p) h

end BGT.Gap.Power.Rotations
