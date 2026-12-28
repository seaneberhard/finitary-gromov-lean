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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {N : ℕ}

theorem coordinates_bound (b : OrthonormalBasis (Fin N) ℂ V) (Y : End ℂ V) {a : ℝ}
    (u : 0 ≤ a) (h : ∀ x, ‖Y x‖ ≤ a * ‖x‖) :
    ‖LinearMap.toMatrixOrthonormal b Y‖ ≤ a := by
  rw [Matrix.l2_opNorm_def,LinearEquiv.trans_apply]
  apply ContinuousLinearMap.opNorm_le_bound _ u
  intro z
  obtain ⟨x,rfl⟩ := b.repr.surjective z
  have e : Matrix.toEuclideanLin (LinearMap.toMatrixOrthonormal b Y) (b.repr x) =
      b.repr (Y x) := by
    have q := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis Y x
    have a (v : V) : ⇑(b.toBasis.repr v) = (b.repr v).ofLp := by
      change b.toBasis.equivFun v = _
      rw [OrthonormalBasis.coe_toBasis_repr]
      rfl
    rw [a,a] at q
    change WithLp.toLp 2 ((LinearMap.toMatrix b.toBasis b.toBasis Y).mulVec (b.repr x).ofLp) = _
    rw [q]
  change ‖Matrix.toEuclideanLin _ (b.repr x)‖ ≤ _
  rw [e,b.repr.norm_map,b.repr.norm_map]
  exact h x

theorem coordinates_trace (b : OrthonormalBasis (Fin N) ℂ V) (Y : End ℂ V) :
    tr N (LinearMap.toMatrixOrthonormal b Y) = LinearMap.trace ℂ V Y :=
  (LinearMap.trace_eq_matrix_trace ℂ b.toBasis Y).symm

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
