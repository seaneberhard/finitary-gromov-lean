/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetAsk
public import PowerGap.FourierPadPolynomial
public import PowerGap.GridJetNorm

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k A L H : ℕ} {u : ℝ}

/-- Small moments off a set with bounded total mass. The central power
is exempt from both requirements. -/
def Focus (r N : ℕ) (t : ℕ → ℝ) (u : ℝ) : Prop :=
  ∃ (D : Finset ℕ) (δ : ℝ), (∀ j ∈ D, 0 < j ∧ j < r ∧ 2*j ≠ r) ∧
    0 ≤ δ ∧ δ + 2*r ≤ u ∧ (∑ j ∈ D, t j) ≤ (N:ℝ) ∧
    (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r → j ∉ D → t j ≤ δ)

theorem Focus.mono {r N : ℕ} {f g : ℕ → ℝ} (h : Focus r N f u)
    (l : ∀ j, 0 < j → j < r → 2*j ≠ r → g j ≤ f j) : Focus r N g u := by
  obtain ⟨D,δ,m,a,b,c,d⟩ := h
  refine ⟨D,δ,m,a,b,?_,fun j jp jr e x => (l j jp jr e).trans (d j jp jr e x)⟩
  refine (sum_le_sum ?_).trans c
  intro j hj
  exact l j (m j hj).1 (m j hj).2.1 (m j hj).2.2

theorem Focus.sparse {r N : ℕ} {f : ℕ → ℝ} (h : Focus r N f u) :
    Growth.FourierPad.Sparse r N f u := by
  obtain ⟨D,δ,m,h⟩ := h
  exact ⟨D,δ,fun j hj => ⟨(m j hj).1,(m j hj).2.1⟩,h⟩

theorem operator_pad (v : Inputs (finrank ℂ V + finrank ℂ V) k A L H u) (kn : k+1 ≤ finrank ℂ V)
    (X : I → End ℂ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : V, Degree W 1 (fun i => inner ℂ x (X i y)))
    (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, A < r → r ≤ L → ∀ ξ : ℂ, ‖ξ‖ = 1 →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - ξ • x‖ ≤ p * ‖x‖) → Focus r (finrank ℂ V)
          (fun j => ‖LinearMap.trace ℂ V (X i ^ j)‖ + (finrank ℂ V:ℝ)*(j*p)) u →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  let b := stdOrthonormalBasis ℂ V
  let M := LinearMap.toMatrixOrthonormal b
  have cols (a c : Fin (finrank ℂ V)) : Degree W 1 (fun i => M (X i) a c) := by
    simp only [M,LinearMap.toMatrixOrthonormal_apply_apply]
    exact rows _ _
  have norm (i : I) : ‖M (X i)‖ ≤ 1 :=
    coordinates_bound b _ (by norm_num) (by simpa only [one_mul] using ctr i)
  obtain ⟨P,d,id,bnd,test⟩ := Growth.FourierPad.padded_polynomial v kn
  refine ⟨fun i => (MvPolynomial.eval (inputs (M (X i)) (star (M (X i)))) P).re,
    (jet_degree one _ (jet_columns (M := fun i => M (X i)) cols) P d).re,?_,?_,?_⟩
  · intro i hi
    simp only [hi,map_one,star_one,id,Complex.one_re]
  · exact fun i => (Complex.abs_re_le_norm _).trans (bnd _ (norm i))
  intro i r lo hi ξ hn p hp bp close small
  refine (Complex.abs_re_le_norm _).trans (test _ r p (norm i) lo hi hp bp ⟨⟨ξ,hn,?_⟩,?_⟩)
  · have eq : (M (X i))^r - ξ • 1 = M (X i ^ r - ξ • 1) := by
      rw [map_sub,map_pow,map_smul,map_one]
    rw [eq]
    exact coordinates_bound b _ hp close
  have e := small.sparse
  simpa only [M,← map_pow,coordinates_trace] using e

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
