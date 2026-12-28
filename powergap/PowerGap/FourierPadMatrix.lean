/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadPack

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {k L Q H m : ℕ} {η ε δ ρ : ℝ}
  {u : ℝ}

theorem pad_matrix (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (c : ∀ i j, Commute J (op ((f i)⁻¹ * f j)))
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : PadCost (finrank ℝ E) k Q L H m η ε ρ δ u) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(264980*(k*L))) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ ceilingCost k L) ∧
      (∀ i j, MixedNear P J ((f i)⁻¹*f j) Q L m η ε ρ δ → |T i j| ≤ jet_suppression k L H η ε) := by
  have coord (i : I) (x y : E) : (fun j => ⟪op ((f i)⁻¹*f j) x,y⟫) ∈ W := by
    have e (j : I) : ⟪op ((f i)⁻¹*f j) x,y⟫ = ⟪op (f j) x,op (f i) y⟫ := by
      rw [map_mul,←ContinuousLinearMap.adjoint_inner_left,counit]
      rfl
    simp_rw [e]
    exact rows x (op (f i) y)
  have center (i j : I) (x : E) : op ((f i)⁻¹*f j) (J x) = J (op ((f i)⁻¹*f j) x) :=
    DFunLike.congr_fun (c i j).eq.symm x
  choose T mem diag bound hit using fun i => compression_pad s h (fun j => (f i)⁻¹*f j)
    one (coord i) (center i) count budget
  refine ⟨T,mem,fun i => diag i i (inv_mul_cancel _),bound,?_⟩
  exact hit

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
