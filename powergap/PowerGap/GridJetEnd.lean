/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetStrong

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

theorem jet_resonant_bound [Fintype I] (big : 6000001 ≤ t)
    (base : divisorBase ≤ t) (s : ScalarList J K) (h : Preserves P J) (f : I → Rot E)
    (safe : ∀ i j, ReturnRule J (2^(t^944000)) (t^277500) (invPower t 1200) ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (control : ∀ i j, i ≠ j → Coherent P J ((f i)⁻¹ * f j) (t^555000)
      (jetPrecision t) (jetPrecision t) (invPower t 280000))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^1000000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^3000001)
    (hit : ∀ i j, i ≠ j → Resonance J (t^555000) ((f i)⁻¹*f j)) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^278504) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨k,h₀,b⟩ := jet_sizes big low dim
  have q : t^277500 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 100) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  exact jet_card (j := 278500) big w s h f safe thin half
    (b.room base) dim (b.degree big) (by decide) (by decide)
    (jet_short big b) (b.long big dp)
    (fun i j ne => first_return s (control i j ne) (hit i j ne))

def JetSecondary (P : Submodule ℝ E) (J : E →L[ℝ] E) (t : ℕ) (V : Rot E) :=
  Coherent P J V (t^14985000) (tower t 25650000)⁻¹ (tower t 25650000)⁻¹ (invPower t 7560000)

omit [Nontrivial P] in
theorem jet_avoids_returns (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (s : ScalarList J K) (h : Preserves P J) (S : Finset I) (f : I → Rot E)
    (safe : ∀ x ∈ S, ∀ y ∈ S, ReturnRule J (heightN t 25488000) (t^7492500) (invPower t 32400)
      ((f x)⁻¹ * f y))
    (thin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → bias J ((f x)⁻¹ * f y) ≤ 1/100)
    (control : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → JetSecondary P J t ((f x)⁻¹ * f y))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^27000000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^81000027)
    (large : 2^(finrank ℝ E*t^7519608) < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ Resonance J (t^14985000) ((f x)⁻¹*f y) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  have d : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! hit
  have rise (i : ℕ) : invPower (t^27) i = invPower t (27*i) := by
    rw [invPower,invPower,power,power,←pow_mul]
  have gap : jetPrecision (t^27) = (tower t 25650000)⁻¹ := by
    rw [jetPrecision,tower,tower,←pow_mul]
  have card := jet_resonant_bound d (base.trans (Nat.le_self_pow (by decide) _)) s h (fun x : S => f x)
    (fun x y => by
      rw [←pow_mul,←pow_mul,rise]
      exact safe x x.property y y.property)
    (fun x y ne => thin x x.property y y.property (fun e => ne (Subtype.ext e)))
    (fun x y ne => by
      rw [←pow_mul,rise,gap]
      exact control x x.property y y.property (fun e => ne (Subtype.ext e)))
    half (by rw [←pow_mul];exact low) (by rw [←pow_mul];exact dim)
    (fun x y ne => by rw [←pow_mul];exact hit x x.property y y.property (fun e => ne (Subtype.ext e)))
  rw [←pow_mul,Fintype.card_coe] at card
  exact large.not_ge card

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
