/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetBoth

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
  {W : Submodule ℝ (I → ℝ)} {k L Q C : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z v : ℝ}

open Front

theorem jet_card [Fintype I]
    (big : 6000001 ≤ t)
    (w : Spectrum.Screen (Labels E) Q H N o t z a)
    (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q z ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (count : finrank ℝ E ≤ 2*finrank ℝ P) (budget : JetCost (finrank ℝ E) k Q L C η ε δ v)
    (dim : finrank ℝ E ≤ t^3000001)
    (deg : orderDegree N t Q o + 264980*(k*L) ≤ finrank ℝ E*t^r)
    (room : 2+r ≤ j) (hi : j ≤ 3000001)
    (first : a^N * ceilingCost k L ≤ invPower t 11^(finrank ℝ E*t^j))
    (second : 2*jet_suppression k L C η ε ≤ invPower t 11^(finrank ℝ E*t^j))
    (all : ∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) ∨ Near P J ((f i)⁻¹*f j) Q L η ε δ) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have sz : finrank ℝ ℝ ≤ finrank ℝ E*t^j := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  have sm := filter_small (i:=10) big dp dim sz deg room le_rfl (by omega)
  apply le_trans _ (filter_price big dp dim sz deg room le_rfl hi)
  exact row_rank f
    (fun _ one rows => jet_tests w s h f safe thin one rows count budget first second all) sm

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
