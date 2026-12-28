/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetBoth
public import PowerGap.FourierPadMatrix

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

variable {N t o r C j L' m : ℕ} {a z v u' ρ δ' v' : ℝ}

open Front

theorem triple_tests (w : Spectrum.Screen (Labels E) Q H N o t z a)
    (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q z ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : JetCost (finrank ℝ E) k Q L C η ε δ v)
    {R : ℕ} (mixed : PadCost (finrank ℝ E) j L L' R m η ε ρ δ' v')
    (first : a^N * ceilingCost k L ≤ u')
    (second : 2*jet_suppression k L C η ε ≤ u')
    (third : 2*jet_suppression j L' R η ε ≤ u')
    (reserve : u' * ceilingCost j L' ≤ u)
    (reserve' : u' * ceilingCost k L ≤ u)
    (all : ∀ i b, i ≠ b → Resonance J Q ((f i)⁻¹*f b) ∨ Near P J ((f i)⁻¹*f b) Q L η ε δ ∨
      MixedNear P J ((f i)⁻¹*f b) L L' m η ε ρ δ') :
    ∃ A : I → I → ℝ, (∀ i, A i ∈ W^(orderDegree N t Q o+264980*(k*L)+264980*(j*L'))) ∧
      (∀ i, A i i = 1) ∧ (∀ i b, i ≠ b → |A i b| ≤ u) := by
  obtain ⟨A,aw,ad,ab,ak⟩ := detect_matrix w s f safe thin one rows
  obtain ⟨B,bw,bd,bb,bk⟩ := jet_matrix s h f (fun i j => (safe i j).central) one rows count budget
  obtain ⟨D,dw,dd,db,dk⟩ := pad_matrix s h f (fun i j => (safe i j).central) one rows count mixed
  refine ⟨fun i b => A i b * B i b * D i b,?_,?_,?_⟩
  · intro i
    rw [pow_add,pow_add]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (aw i) (bw i)) (dw i)
  · intro i
    change A i i * B i i * D i i = 1
    rw [ad,bd,dd,one_mul,one_mul]
  intro i b ne
  rw [abs_mul,abs_mul]
  rcases all i b ne with l|r|r
  · have v₀ := (mul_le_mul (ak i b ne l) (bb i b) (abs_nonneg _) (pow_nonneg w.pos _)).trans first
    exact (mul_le_mul v₀ (db i b) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans v₀)).trans reserve
  · have v₀ := (mul_le_mul (ab i b) (bk i b r) (abs_nonneg _) (by norm_num)).trans second
    exact (mul_le_mul v₀ (db i b) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans v₀)).trans reserve
  rw [mul_right_comm]
  have v₀ := (mul_le_mul (ab i b) (dk i b r) (abs_nonneg _) (by norm_num)).trans third
  exact (mul_le_mul v₀ (bb i b) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans v₀)).trans reserve'

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
