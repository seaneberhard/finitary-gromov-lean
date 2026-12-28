/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadBound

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

def CyclicSecondary (P : Submodule ℝ E) (J : E →L[ℝ] E) (t : ℕ) (V : Rot E) :=
  CyclicData P J V (t^15660000) (t^7620021) (tower t 25920000)⁻¹ (tower t 25920000)⁻¹ (invPower t 7668000) (invPower t 9639000)

omit [Nontrivial P] in
theorem cyclic_avoids_returns (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (s : ScalarList J K) (h : Preserves P J) (S : Finset I) (f : I → Rot E)
    (safe : ∀ x ∈ S, ∀ y ∈ S, ReturnRule J (heightN t 25488000) (t^4792500) (invPower t 32400)
      ((f x)⁻¹ * f y))
    (thin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → bias J ((f x)⁻¹ * f y) ≤ 1/100)
    (control : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → CyclicSecondary P J t ((f x)⁻¹ * f y))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^27000000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^81000027)
    (large : 2^(finrank ℝ E*t^6196608) < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ Resonance J (t^15660000) ((f x)⁻¹*f y) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  have d : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! hit
  have rise (i : ℕ) : invPower (t^27) i = invPower t (27*i) := by
    rw [invPower,invPower,power,power,←pow_mul]
  have gap : longPrecision (t^27) = (tower t 25920000)⁻¹ := by
    rw [longPrecision,tower,tower,←pow_mul]
  have card := cyclic_bound d (base.trans (Nat.le_self_pow (by decide) _)) s h (fun x : S => f x)
    (fun x y => by
      rw [←pow_mul,←pow_mul,rise]
      exact safe x x.property y y.property)
    (fun x y ne => thin x x.property y y.property (fun e => ne (Subtype.ext e)))
    (fun x y ne => by
      rw [←pow_mul,←pow_mul,rise,rise,gap]
      exact control x x.property y y.property (fun e => ne (Subtype.ext e)))
    half (by rw [←pow_mul];exact low) (by rw [←pow_mul];exact dim)
    (fun x y ne => by rw [←pow_mul];exact hit x x.property y y.property (fun e => ne (Subtype.ext e)))
  rw [←pow_mul,Fintype.card_coe] at card
  exact large.not_ge card

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
