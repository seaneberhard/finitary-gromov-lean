/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadDivide
public import PowerGap.FourierPadTriple
public import PowerGap.FourierPadBuffer

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000

theorem cyclic_bound [Fintype I] (big : 6000001 ≤ t)
    (base : divisorBase ≤ t) (s : ScalarList J K) (h : Preserves P J) (f : I → Rot E)
    (safe : ∀ i j, ReturnRule J (2^(t^944000)) (t^177500) (invPower t 1200) ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (control : ∀ i j, i ≠ j → CyclicData P J ((f i)⁻¹ * f j) (t^580000) (t^282223)
      (longPrecision t) (longPrecision t) (invPower t 284000) (invPower t 357000))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^1000000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^3000001)
    (hit : ∀ i j, i ≠ j → Resonance J (t^580000) ((f i)⁻¹*f j)) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^229504) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨k,h₀,b⟩ := middle_sizes big low dim
  obtain ⟨l,h₁,c⟩ := long_sizes big low dim
  have q : t^177500 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 100) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  have sz : finrank ℝ ℝ ≤ finrank ℝ E*t^229500 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  have deg := triple_degree big b c
  have room : 2+229002 ≤ 229500 := by decide
  have sm := filter_small (i:=10) big dp dim sz deg room le_rfl (by omega)
  apply le_trans _ (filter_price big dp dim sz deg room le_rfl (by decide))
  have upper := (b.ceiling big).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 178001 ≤ 229001)) _)
  exact row_rank f (fun _ one rows =>
    triple_tests w s h f safe thin one rows half (b.room base) (c.room base low)
      (middle_short big b) (b.long big dp) (c.long big dp)
      (triple_reserve big (Real.exp_pos _).le (c.ceiling big))
      (triple_reserve big (Real.exp_pos _).le upper)
      (fun i j ne => cyclic_return s base (control i j ne) (hit i j ne))) sm

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
