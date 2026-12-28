/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadCost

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
  {W : Submodule ℝ (I → ℝ)} {k L Q H : ℕ} {η ε δ : ℝ}

variable {u ρ : ℝ} {m : ℕ}

theorem compression_pad (s : ScalarList J K) (h : Preserves P J)
    (X : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (X i) x,y⟫) ∈ W)
    (c : ∀ i x, op (X i) (J x) = J (op (X i) x))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (b : PadCost (finrank ℝ E) k Q L H m η ε ρ δ u) :
    ∃ F : I → ℝ, F ∈ W^(264980*(k*L)) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ ceilingCost k L) ∧
      (∀ i, MixedNear P J (X i) Q L m η ε ρ δ → |F i| ≤ jet_suppression k L H η ε) := by
  let Y i := pack P (op (X i))
  have fit : ∀ N, finrank ℝ P ≤ 2*N → N ≤ finrank ℝ P →
      Inputs (N+N) k Q L H u ∧ k+1 ≤ N := by
    intro N low high
    exact b.fit N (by omega) (high.trans P.finrank_le)
  obtain ⟨F,w,a,bc,t⟩ := real_pad (pack_scalar h s) fit Y one (packed_rows rows)
    (fun i => pack_commutes h (c i)) (fun i => pack_contract (X i))
  refine ⟨F,w,?_,bc,?_⟩
  · intro i m
    apply a
    simp only [Y,m,map_one,pack_one]
  intro i near
  obtain ⟨r,hr,lo,shift,ret,D,ca,ok,small⟩ := near
  obtain ⟨ξ,n,v,z⟩ := ret
  have w₀ := b.shift
  have e := b.scalar
  have lr := (Finset.mem_Icc.mp hr).2
  have ld : r*η+ε ≤ L*η+ε := by gcongr
  have d := P.finrank_le
  have cc : 0 ≤ ceilingCost k L := (Real.exp_pos _).le
  apply le_trans (t i r lo lr ξ n (fun eq => v (real_axis h s eq)) (r*η+ε)
    (fun j => finrank ℝ E*(r*η+if j ∈ D then ρ else δ)) (by positivity) (ld.trans b.small)
    (packed_return shift h z) (fun _ jp jr ne => pack_moments shift h s small jp jr ne) _)
  · unfold jet_suppression
    gcongr
  intro N lo hi
  exact b.focus (by omega) (hi.trans d) lr D ca ok

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
