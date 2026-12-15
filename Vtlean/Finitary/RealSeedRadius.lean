import Vtlean.Finitary.CayleySeed

/-!
# Cutoff seeds at real radii

The dyadic count is taken from the real-radius volume bound. Only the cutoff
width is rounded. This avoids replacing a real radius by its smaller floor
inside a polynomial upper bound.
-/

namespace Vtlean.Finitary

/-- Rounding a radius at least two loses at most a factor of two. -/
theorem real_radius_floor_bounds {R : ℝ} (hR : 2 ≤ R) :
    2 ≤ ⌊R⌋₊ ∧ R / 2 ≤ (⌊R⌋₊ : ℝ) ∧ (⌊R⌋₊ : ℝ) ≤ R := by
  have hf := Nat.lt_floor_add_one R
  refine ⟨Nat.le_floor hR, by linarith, Nat.floor_le (by linarith)⟩

/-- A continuous scale inequality supplies the integer annulus-width condition. -/
theorem real_radius_annuli_scale {R d : ℝ} (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hscale : 32 * (d * Real.log R / Real.log 2) ≤ R) :
    8 * dyadicAnnuli R d ≤ ⌊R⌋₊ := by
  have hℓ := dyadicAnnuli_le hR hd
  have hf := (real_radius_floor_bounds hR).2.1
  have h : (8 : ℝ) * dyadicAnnuli R d ≤ (⌊R⌋₊ : ℝ) := by linarith
  exact_mod_cast h

/-- The same cutoff at the floored radius has the real-radius parameter bound. -/
theorem cutoff_epsilon_real_radius_le {R d : ℝ} (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hscale : 8 * dyadicAnnuli R d ≤ ⌊R⌋₊) :
    4 * (1 / ((⌊R⌋₊ / (4 * dyadicAnnuli R d) : ℕ) : ℝ)) ^ 2 ≤
      (4096 / (Real.log 2) ^ 2) * (d * Real.log R / R) ^ 2 := by
  have hℓ := dyadicAnnuli_pos (by linarith : 1 < R) (by linarith : 0 < d)
  have hcut := cutoff_epsilon_le ⌊R⌋₊ (dyadicAnnuli R d) hℓ hscale
  have hℓbound := dyadicAnnuli_le hR hd
  obtain ⟨hf2, hfhalf, _⟩ := real_radius_floor_bounds hR
  have hfpos : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast (show 0 < ⌊R⌋₊ by omega)
  have hRpos : 0 < R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hratio : (dyadicAnnuli R d : ℝ) / ⌊R⌋₊ ≤ 4 * (d * Real.log R / Real.log 2) / R := by
    apply (div_le_div_iff₀ hfpos hRpos).mpr
    have hmul := mul_le_mul_of_nonneg_right hℓbound hRpos.le
    have hnonneg : 0 ≤ d * Real.log R / Real.log 2 := by positivity
    have hfloor := mul_le_mul_of_nonneg_left hfhalf hnonneg
    nlinarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (dyadicAnnuli R d : ℝ) / ⌊R⌋₊ by positivity) hratio 2
  calc _ ≤ 256 * (dyadicAnnuli R d : ℝ) ^ 2 / (⌊R⌋₊ : ℝ) ^ 2 := hcut
    _ ≤ 256 * (4 * (d * Real.log R / Real.log 2) / R) ^ 2 := by
      simpa only [div_pow, mul_div_assoc] using mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 256)
    _ = _ := by ring

open scoped lp
variable {G : Type*} [Group G] [DecidableEq G]

/-- A normalized regular seed from a real-radius volume bound; no polynomial
bound at the smaller integer radius is assumed. -/
theorem exists_regular_seed_of_real_radius_growth (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hscale : 32 * (d * Real.log R / Real.log 2) ≤ R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R⌋₊) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ (4096 / (Real.log 2) ^ 2) * (d * Real.log R / R) ^ 2 ∧
      ∃ φ : ℓ²(G, ℂ), RegularSeedProperties S ε
        (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε φ) := by
  let ℓ := dyadicAnnuli R d
  let m := ⌊R⌋₊ / (4 * ℓ)
  have hℓ : 0 < ℓ := dyadicAnnuli_pos (by linarith) (by linarith)
  have hscale' := real_radius_annuli_scale hR hd hscale
  have hvol' : (wordBall S ⌊R⌋₊).card ≤ 2 ^ ℓ := by
    exact_mod_cast hvol.trans (polynomial_le_dyadic (by linarith) d)
  obtain ⟨g, hg⟩ := hproper
  obtain ⟨hm, hvm, hgm⟩ := cutoff_scale_inputs S ⌊R⌋₊ ℓ hℓ hscale' hvol' g hg
  obtain ⟨i, hi, c, hc, hk⟩ := exists_regular_seed_of_wordBall_growth S hS hsym hgen ℓ m hℓ hm hvm g hgm
  refine ⟨4 * (1 / (m : ℝ)) ^ 2, ?_, ?_, c • ballCutoff S hsym hgen i m, hk⟩
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  · exact cutoff_epsilon_real_radius_le hR hd hscale'

/-- The manuscript seed radius lies between two and the original radius. -/
theorem manuscript_seed_radius_bounds {R : ℝ} (hR : 1 ≤ R)
    (hlog : 40 ≤ Real.log R) :
    2 ≤ R ^ (0.4 : ℝ) ∧ R ^ (0.4 : ℝ) ≤ R := by
  have hRpos : 0 < R := by linarith
  constructor
  · apply (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
      (Real.rpow_pos_of_pos hRpos _)).mp
    rw [Real.log_rpow hRpos]
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  · simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (0.4 : ℝ) ≤ 1)

/-- The inflated degree exactly compensates for the smaller real radius. -/
theorem manuscript_seed_radius_identities {R : ℝ} (hR : 0 < R) (d : ℝ) :
    (2.5 * d) * Real.log (R ^ (0.4 : ℝ)) = d * Real.log R ∧
    (R ^ (0.4 : ℝ)) ^ (2.5 * d) = R ^ d := by
  constructor
  · rw [Real.log_rpow hR]
    ring
  · rw [← Real.rpow_mul hR.le]
    congr 1
    ring

/-- The actual floored small ball inherits the original real-radius volume
bound, with exact degree `2.5d`. -/
theorem manuscript_seed_volume_bound (S : Finset G) {R d : ℝ} (hR : 1 ≤ R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) :
    ((wordBall S ⌊R ^ (0.4 : ℝ)⌋₊).card : ℝ) ≤
      (R ^ (0.4 : ℝ)) ^ (2.5 * d) := by
  have hpow : R ^ (0.4 : ℝ) ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (0.4 : ℝ) ≤ 1)
  have hball := Finset.card_le_card (wordBall_mono S (Nat.floor_mono hpow))
  rw [(manuscript_seed_radius_identities (by linarith) d).2]
  have hball' : ((wordBall S ⌊R ^ (0.4 : ℝ)⌋₊).card : ℝ) ≤
      (wordBall S ⌊R⌋₊).card := by exact_mod_cast hball
  exact hball'.trans hvol

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- One original volume bound supplies the seed at `R^0.4` and the entropy
window at `R`, using the same generating set with the identity removed. -/
theorem exists_manuscript_seed_and_entropy_time (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 1 ≤ d)
    (hscale : 32 * (d * Real.log R / Real.log 2) ≤ R ^ (0.4 : ℝ))
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) :
    ∃ hT : (S.erase 1).Nonempty, ∃ n : ℕ,
      R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy (S.erase 1) hT n -
        generatorEntropy (S.erase 1) hT (n - 1)) ≤ 40 * d ∧
      ∃ ε : ℝ, 0 < ε ∧
        ε ≤ (4096 / (Real.log 2) ^ 2) * (d * Real.log R / R ^ (0.4 : ℝ)) ^ 2 ∧
        ∃ φ : ℓ²(G, ℂ), RegularSeedProperties (S.erase 1) ε
          (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ) := by
  have hT := erase_one_nonempty_of_proper_ball S hsym hgen ⌊R ^ (0.4 : ℝ)⌋₊ hproper
  have hsymT := symmetric_erase_one S hsym
  have hgenT : Subgroup.closure (S.erase 1 : Set G) = ⊤ := by rw [closure_erase_one, hgen]
  have hid := (manuscript_seed_radius_identities (by linarith : 0 < R) d).1
  have hscale' : 32 * ((2.5 * d) * Real.log (R ^ (0.4 : ℝ)) / Real.log 2) ≤
      R ^ (0.4 : ℝ) := by rwa [hid]
  obtain ⟨ε, hε, heps, φ, hk⟩ := exists_regular_seed_of_real_radius_growth
    (S.erase 1) hT hsymT hgenT (manuscript_seed_radius_bounds hR hlog).1
    (by linarith : 1 ≤ 2.5 * d) hscale'
    (by simpa using manuscript_seed_volume_bound S hR hvol) (by simpa using hproper)
  obtain ⟨n, hn0, hn1, hn2⟩ := exists_good_generator_entropy_time (S.erase 1) hT hsymT
    (Finset.notMem_erase 1 S) hgenT hR hlog (by linarith : 0 ≤ d) (by simpa using hvol)
  exact ⟨hT, n, hn0, hn1, hn2, ε, hε, by simpa only [hid] using heps, φ, hk⟩

end Vtlean.Finitary
