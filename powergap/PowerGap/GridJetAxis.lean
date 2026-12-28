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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : End ℝ V}

theorem ComplexAxis.skew (h : ComplexAxis J) (x y : V) :
    ⟪J y,x⟫ = -⟪J x,y⟫ := by
  have z := h.perp (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h.perp,h.perp] at z
  rw [real_inner_comm x,real_inner_comm y]
  linarith

def pairedInner (J : End ℝ V) (x y : V) : ℂ := ⟨⟪x,y⟫,⟪J x,y⟫⟩

@[reducible] def alongAxis [NormedSpace ℂ V] (h : ComplexAxis J) (a : Acts J) :
    InnerProductSpace ℂ V where
  inner := pairedInner J
  norm_sq_eq_re_inner x := (real_inner_self_eq_norm_sq x).symm
  conj_inner_symm x y := by
    apply Complex.ext
    · exact real_inner_comm x y
    · change -⟪J y,x⟫ = ⟪J x,y⟫
      rw [h.skew, neg_neg]
  add_left x y z := by
    apply Complex.ext <;> simp only [pairedInner,map_add,inner_add_left,Complex.add_re,
      Complex.add_im]
  smul_left x y r := by
    have sq : J (J x) = -x := by
      change (J * J) x = _
      rw [h.sq]
      rfl
    rw [a r]
    apply Complex.ext <;> simp only [pairedInner,map_add,map_smul,sq,inner_add_left,
      real_inner_smul_left,inner_neg_left,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im] <;> ring

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
