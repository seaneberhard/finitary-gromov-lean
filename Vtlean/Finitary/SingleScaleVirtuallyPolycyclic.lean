import Vtlean.Finitary.NonVPMultiscaleGrowth

/-! # The single-exponential finitary virtual-polycyclic criterion -/

namespace Vtlean.Finitary

universe u

/-- A positive logarithmic lower growth bound controls every polynomial upper
growth scale. The power is exactly the reciprocal excess over linear growth. -/
theorem log_radius_le_of_polynomial_and_log_growth {b a R d : ℝ}
    (hb : 0 < b) (ha : 1 < a) (hR : 1 < R)
    (hgrowth : b * (Real.log R) ^ a ≤ d * Real.log R) :
    Real.log R ≤ b ^ (-(1 / (a - 1))) * d ^ (1 / (a - 1)) := by
  have hL : 0 < Real.log R := Real.log_pos hR
  have hpow : (Real.log R) ^ a = (Real.log R) ^ (a - 1) * Real.log R := by
    calc
      _ = (Real.log R) ^ ((a - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
  have hbound : b * (Real.log R) ^ (a - 1) ≤ d := by
    rw [hpow] at hgrowth
    nlinarith
  exact log_radius_le_of_log_growth hb (by linarith : 0 < a - 1) hL.le hbound

/-- The manuscript's main single-scale conclusion for actual symmetric finite
generators: one constant before the group forces VP at exp(C*d^(1+ε)). -/
theorem single_scale_virtuallyPolycyclic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G] [DecidableEq G],
      ∀ (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      ∀ R d : ℝ, 1 ≤ d → Real.exp (C * d ^ (1 + ε)) ≤ R →
        ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d → IsVirtuallyPolycyclic G := by
  let η := ε / (1 + ε)
  have hden : 0 < 1 + ε := by linarith
  have hη : 0 < η := div_pos hε hden
  have hηmax : η < 1 := (div_lt_one hden).mpr (by linarith)
  have hηeq : η * (1 + ε) = ε := by dsimp only [η]; field_simp
  have hroot : 1 / ((2 - η) - 1) = 1 + ε := by
    apply (div_eq_iff (by linarith : (2 - η) - 1 ≠ 0)).mpr
    nlinarith
  obtain ⟨b, hb, hgrowth⟩ := nonVP_log_growth_two_sub.{u} hη hηmax
  let C₀ := b ^ (-(1 + ε))
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos hb _
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro G _ _ S hsym hgen R d hd hscale hvol
  have hDp : 0 < d ^ (1 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 1 < R := (Real.one_lt_exp_iff.mpr
    (mul_pos (by linarith : 0 < C₀ + 1) hDp)).trans_le hscale
  by_contra hnonVP
  have hcard : (0 : ℝ) < (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S _⟩
  have hlogvol := Real.log_le_log hcard hvol
  rw [Real.log_rpow (by linarith : 0 < R)] at hlogvol
  have hbound := log_radius_le_of_polynomial_and_log_growth hb
    (by linarith : 1 < 2 - η) hR
    ((hgrowth S hsym hgen hnonVP R hR.le).trans hlogvol)
  rw [hroot] at hbound
  have hlower := Real.log_le_log (Real.exp_pos _) hscale
  rw [Real.log_exp] at hlower
  change Real.log R ≤ C₀ * d ^ (1 + ε) at hbound
  nlinarith

end Vtlean.Finitary
