/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetLift

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type} {W : Submodule ℝ (I → ℝ)} {k A L H : ℕ} {u : ℝ} {J : End ℝ V}

omit [FiniteDimensional ℝ V] in
theorem double_rows {X : I → End ℝ V}
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (x y : Twice V) : (fun i => ⟪twice (X i) x,y⟫) ∈ W := by
  simp_rw [WithLp.prod_inner_apply]
  exact W.add_mem (rows x.fst y.fst) (rows x.snd y.snd)

theorem real_jet (hj : ComplexAxis J ∨ J = 0)
    (v : ∀ N, finrank ℝ V ≤ 2*N → N ≤ finrank ℝ V → Inputs N k A L H u ∧ k + 1 ≤ N)
    (X : I → End ℝ V) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y, (fun i => ⟪X i x,y⟫) ∈ W)
    (c : ∀ i x, X i (J x) = J (X i x)) (ctr : ∀ i x, ‖X i x‖ ≤ ‖x‖) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, ∀ r : ℕ, A < r → r ≤ L → ∀ ξ : ℂ, ‖ξ‖ = 1 → (J = 0 → ξ.im = 0) →
        ∀ p δ : ℝ, 0 ≤ p → p ≤ 1/4 → 0 ≤ δ →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ p * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ) →
        2*δ+2*(finrank ℝ V:ℝ)*(r*p) ≤ u →
          |F i| ≤ ceilingCost k L * (4*p)^(H+1)) := by
  rcases hj with hj|hj
  · obtain ⟨F,w,d,b,t⟩ := axis_jet hj (fun N e => v N e.ge (by omega)) X one rows c ctr
    refine ⟨F,w,d,b,?_⟩
    intro i r lo hi ξ hn _ p δ hp bp dp close small budget
    apply t i r lo hi ξ hn p δ hp bp close small
    linarith [show 0 ≤ (finrank ℝ V:ℝ)*(r*p) by positivity]
  subst J
  have dims (N) (e : 2*N = finrank ℝ (Twice V)) :
      Inputs N k A L H u ∧ k + 1 ≤ N := by
    rw [twice_dim] at e
    apply v <;> omega
  obtain ⟨F,w,d,b,t⟩ := axis_jet exchange_axis dims (fun i => twice (X i)) one
    (double_rows rows) (fun i => twice_swap (X i)) (fun i => twice_contract (ctr i))
  refine ⟨F,w,?_,b,?_⟩
  · intro i m
    apply d
    rw [m,twice_one]
  intro i r lo hi ξ hn re p δ hp bp dp close small budget
  apply t i r lo hi ξ hn p (2*δ) hp bp
  · intro x
    rw [twice_pow,re rfl,zero_smul,add_zero]
    apply twice_return hp _ x
    intro y
    simpa using close y
  · intro j jp jr ne
    rw [twice_pow,twice_trace,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),twice_mixed,abs_zero]
    exact ⟨mul_le_mul_of_nonneg_left (small j jp jr ne).1 (by norm_num),by positivity⟩
  rw [twice_dim,Nat.cast_mul,Nat.cast_ofNat]
  exact budget

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
