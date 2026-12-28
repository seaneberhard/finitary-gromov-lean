/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetPack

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
  {u : ℝ}

theorem jet_matrix (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (c : ∀ i j, Commute J (op ((f i)⁻¹ * f j)))
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : JetCost (finrank ℝ E) k Q L H η ε δ u) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(264980*(k*L))) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ ceilingCost k L) ∧
      (∀ i j, Near P J ((f i)⁻¹*f j) Q L η ε δ → |T i j| ≤ jet_suppression k L H η ε) := by
  have coord (i : I) (x y : E) : (fun j => ⟪op ((f i)⁻¹*f j) x,y⟫) ∈ W := by
    have e (j : I) : ⟪op ((f i)⁻¹*f j) x,y⟫ = ⟪op (f j) x,op (f i) y⟫ := by
      rw [map_mul,←ContinuousLinearMap.adjoint_inner_left,counit]
      rfl
    simp_rw [e]
    exact rows x (op (f i) y)
  have center (i j : I) (x : E) : op ((f i)⁻¹*f j) (J x) = J (op ((f i)⁻¹*f j) x) :=
    DFunLike.congr_fun (c i j).eq.symm x
  choose T mem diag bound hit using fun i => compression_jet s h (fun j => (f i)⁻¹*f j)
    one (coord i) (center i) count budget
  refine ⟨T,mem,fun i => diag i i (inv_mul_cancel _),bound,?_⟩
  exact hit

variable {N t o r C : ℕ} {a z v : ℝ}
open Front
theorem jet_tests (w : Spectrum.Screen (Labels E) Q H N o t z a)
    (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q z ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : JetCost (finrank ℝ E) k Q L C η ε δ v)
    (first : a^N * ceilingCost k L ≤ u)
    (second : 2*jet_suppression k L C η ε ≤ u)
    (all : ∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) ∨ Near P J ((f i)⁻¹*f j) Q L η ε δ) :
    ∃ R : I → I → ℝ, (∀ i, R i ∈ W^(orderDegree N t Q o+264980*(k*L))) ∧
      (∀ i, R i i = 1) ∧ (∀ i j, i ≠ j → |R i j| ≤ u) := by
  obtain ⟨A,aw,ad,ab,ak⟩ := detect_matrix w s f safe thin one rows
  obtain ⟨B,bw,bd,bb,bk⟩ := jet_matrix s h f (fun i j => (safe i j).central) one rows count budget
  refine ⟨fun i j => A i j * B i j,?_,?_,?_⟩
  · intro i
    rw [pow_add]
    exact Submodule.mul_mem_mul (aw i) (bw i)
  · intro i
    change A i i * B i i = 1
    rw [ad,bd,one_mul]
  intro i j ne
  rw [abs_mul]
  rcases all i j ne with l|r
  · exact (mul_le_mul (ak i j ne l) (bb i j) (abs_nonneg _) (pow_nonneg w.pos _)).trans first
  exact (mul_le_mul (ab i j) (bk i j r) (abs_nonneg _) (by norm_num)).trans second

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
