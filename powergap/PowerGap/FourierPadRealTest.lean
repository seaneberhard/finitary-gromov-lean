/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLift
public import PowerGap.GridJetReal

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k A L H : ℕ} {u : ℝ} {J : End ℝ V}

theorem real_pad (hj : ComplexAxis J ∨ J = 0)
    (v : ∀ N, finrank ℝ V ≤ 2*N → N ≤ finrank ℝ V → Inputs (N+N) k A L H u ∧ k + 1 ≤ N)
    (X : I → End ℝ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (c : ∀ i x, X i (J x) = J (X i x)) (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, A < r → r ≤ L → ∀ ξ : ℂ, ‖ξ‖ = 1 → (J = 0 → ξ.im = 0) →
        ∀ (p : ℝ) (δ : ℕ → ℝ), 0 ≤ p → p ≤ 1/4 →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ p * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ j ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ j) →
        (∀ N, finrank ℝ V ≤ 2*N → N ≤ finrank ℝ V →
          Focus r N (fun j => 2*δ j + (N:ℝ)*(j*p)) u) →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  rcases hj with hj|hj
  · obtain ⟨F,w,d,b,t⟩ := axis_pad hj (fun N e => v N e.ge (by omega)) X one rows c ctr
    refine ⟨F,w,d,b,?_⟩
    intro i r lo hi ξ hn _ p δ hp bp close small budget
    apply t i r lo hi ξ hn p δ hp bp close small
    intro N e
    apply (budget N e.ge (by omega)).mono
    intro j jp jr ne
    have z := (abs_nonneg _).trans (small j jp jr ne).1
    linarith only [z]
  subst J
  have dims (N) (e : 2*N = finrank ℝ (Twice V)) :
      Inputs (N+N) k A L H u ∧ k + 1 ≤ N := by
    rw [twice_dim] at e
    apply v <;> omega
  obtain ⟨F,w,d,b,t⟩ := axis_pad exchange_axis dims (fun i => twice (X i)) one
    (double_rows rows) (fun i => twice_swap (X i)) (fun i => twice_contract (ctr i))
  refine ⟨F,w,?_,b,?_⟩
  · intro i m
    apply d
    rw [m,twice_one]
  intro i r lo hi ξ hn re p δ hp bp close small budget
  apply t i r lo hi ξ hn p (fun j => 2*δ j) hp bp
  · intro x
    rw [twice_pow,re rfl,zero_smul,add_zero]
    apply twice_return hp _ x
    intro y
    simpa using close y
  · intro j jp jr ne
    rw [twice_pow,twice_trace,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),twice_mixed,abs_zero]
    have z := (abs_nonneg _).trans (small j jp jr ne).1
    exact ⟨mul_le_mul_of_nonneg_left (small j jp jr ne).1 (by norm_num),by positivity⟩
  intro N e
  rw [twice_dim] at e
  exact budget N (by omega) (by omega)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
