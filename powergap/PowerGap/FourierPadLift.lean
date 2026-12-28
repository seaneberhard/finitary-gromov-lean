/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetAxis
public import PowerGap.FourierPadOperator

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k A L H : ℕ} {u : ℝ} {J : End ℝ V}

theorem axis_pad (hj : ComplexAxis J)
    (v : ∀ N, 2*N = finrank ℝ V → Inputs (N+N) k A L H u ∧ k + 1 ≤ N)
    (X : I → End ℝ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (c : ∀ i x, X i (J x) = J (X i x)) (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, A < r → r ≤ L → ∀ ξ : ℂ, ‖ξ‖ = 1 →
        ∀ (p : ℝ) (δ : ℕ → ℝ), 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ p * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ j ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ j) →
        (∀ N, 2*N = finrank ℝ V → Focus r N (fun j => δ j + (N:ℝ)*(j*p)) u) →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  obtain ⟨sc,tow,a⟩ := module_exists hj
  have act : Acts J := a
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have eq := finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at eq
  choose Y y using fun i => lift act (X i) (c i)
  let _ := alongAxis hj act
  have cols (x z : V) : Degree W 1 (fun i => inner ℂ x (Y i z)) := by
    constructor
    · change (fun i => ⟪x,Y i z⟫) ∈ W^1
      simp only [pow_one,y,real_inner_comm _ x]
      exact rows z x
    · change (fun i => ⟪J x,Y i z⟫) ∈ W^1
      simp only [pow_one,y,real_inner_comm _ (J x)]
      exact rows z (J x)
  obtain ⟨inp,kn⟩ := v _ eq
  obtain ⟨F,w,d,b,t⟩ := operator_pad inp kn Y one cols (fun i z => by rw [y]; exact ctr _ _)
  refine ⟨F,w,?_,b,?_⟩
  · intro i id
    apply d
    ext z
    rw [y,id]
    rfl
  intro i r lo hi ξ hn p δ hp bp close small budget
  apply t i r lo hi ξ hn p hp bp
  · intro x
    rw [pow_lift (y i),act ξ]
    exact close x
  apply (budget _ eq).mono
  intro j jp jr ne
  apply add_le_add_left
  obtain ⟨p₁,p₂⟩ := small j jp jr ne
  rw [(lifted_traces act (y i) j).1,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at p₁
  rw [(lifted_traces act (y i) j).2,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at p₂
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [p₁,p₂])

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
