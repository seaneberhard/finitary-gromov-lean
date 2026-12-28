/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProjected
public import PowerGap.GridJetSeriesFlat

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {I T : Type} {W : Submodule ℝ (I → ℝ)} {n : ℕ}

theorem columns_product (x : I → T → ℂ) (rows : ∀ u, Degree W 1 (fun i => x i u))
    (p : T →₀ ℕ) (s : Finset T) :
    Degree W (∑ j ∈ s, p j) (fun i => ∏ j ∈ s, x i j ^ p j) := by
  have h (j : T) (a : ℕ) : Degree W a (fun i => x i j ^ a) := by
    induction a with
    | zero => simp only [pow_zero]; exact Degree.const _
    | succ a ih =>
      simp only [pow_succ]
      exact ih.mul (rows j)
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact Degree.const _
  | @insert j s hj ih =>
    rw [sum_insert hj]
    simp only [prod_insert hj]
    exact (h _ _).mul ih

theorem jet_degree (one : (1 : I → ℝ) ∈ W)
    (x : I → T → ℂ) (rows : ∀ u, Degree W 1 (fun i => x i u))
    (P : MvPolynomial T ℂ) (bound : P.totalDegree ≤ n) :
    Degree W n (fun i => MvPolynomial.eval (x i) P) := by
  simp_rw [MvPolynomial.eval_eq]
  apply Degree.sum P.support (fun d i => P.coeff d * ∏ j ∈ d.support, x i j ^ d j)
  intro d hd
  exact ((columns_product x rows d d.support).scale _).mono one
    ((MvPolynomial.le_totalDegree hd).trans bound)

theorem jet_columns {N : ℕ} {M : I → Mat N}
    (rows : ∀ a b, Degree W 1 (fun i => M i a b)) :
    ∀ u, Degree W 1 (fun i => inputs (M i) (star (M i)) u) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact rows i j
  · exact (rows j i).conjugate

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
