import Vtlean.Finitary.RealSeedRadius

/-!
# Seed estimates from a single logarithmic scale condition

An explicit absolute constant is used for absorption of the degree, logarithm,
and cutoff constants. Optimizing it is unnecessary for the finitary theorem.
-/

namespace Vtlean.Finitary

/-- Absorb all seed numerator factors into the small exponent `0.01`. -/
theorem seed_numerator_le_rpow {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R) :
    (64 / Real.log 2) * (d * Real.log R) ≤ R ^ (0.01 : ℝ) := by
  have hRp : 0 < R := by linarith
  have hdp : 0 < d := by linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd
  have hlR : 100000000 ≤ Real.log R := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hc : (64 : ℝ) / Real.log 2 ≤ 128 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hconst : (128 : ℝ) ≤ R ^ (0.0025 : ℝ) := by
    rw [Real.rpow_def_of_pos hRp]
    have := Real.add_one_le_exp (Real.log R * 0.0025)
    linarith
  have hdegree : d ≤ R ^ (0.0025 : ℝ) := by
    apply (Real.log_le_log_iff hdp (Real.rpow_pos_of_pos hRp _)).mp
    rw [Real.log_rpow hRp]
    linarith
  have hlog : Real.log R ≤ R ^ (0.005 : ℝ) := by
    rw [Real.rpow_def_of_pos hRp]
    have he := Real.quadratic_le_exp_of_nonneg
      (show 0 ≤ Real.log R * 0.005 by positivity)
    have hm := mul_nonneg (show 0 ≤ Real.log R by linarith)
      (show 0 ≤ Real.log R - 100000000 by linarith)
    nlinarith
  calc (64 / Real.log 2) * (d * Real.log R)
      ≤ 128 * (d * Real.log R) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (R ^ (0.0025 : ℝ) * R ^ (0.0025 : ℝ)) * R ^ (0.005 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul hconst hdegree hdp.le (by positivity))
        hlog (by positivity) (by positivity)
    _ = R ^ (0.01 : ℝ) := by rw [← Real.rpow_add hRp, ← Real.rpow_add hRp]; norm_num

/-- The annulus-width condition follows from the same large-radius hypothesis. -/
theorem manuscript_seed_scale_of_log {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R) :
    32 * (d * Real.log R / Real.log 2) ≤ R ^ (0.4 : ℝ) := by
  have hnum := seed_numerator_le_rpow hR hd hscale
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR := Real.log_nonneg hR
  have hleft : 32 * (d * Real.log R / Real.log 2) ≤
      (64 / Real.log 2) * (d * Real.log R) := by
    have : 0 ≤ d * Real.log R / Real.log 2 := by positivity
    nlinarith [show (64 / Real.log 2) * (d * Real.log R) =
      64 * (d * Real.log R / Real.log 2) by ring]
  exact hleft.trans (hnum.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)))

/-- The actual cutoff parameter is at most `R^-0.78` at the manuscript radius. -/
theorem manuscript_seed_epsilon_le_rpow {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R) :
    (4096 / (Real.log 2) ^ 2) * (d * Real.log R / R ^ (0.4 : ℝ)) ^ 2 ≤
      R ^ (-0.78 : ℝ) := by
  have hRp : 0 < R := by linarith
  have hn := seed_numerator_le_rpow hR hd hscale
  have hlogR := Real.log_nonneg hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio := div_le_div_of_nonneg_right hn (Real.rpow_nonneg hRp.le (0.4 : ℝ))
  have hnonneg : 0 ≤ ((64 / Real.log 2) * (d * Real.log R)) / R ^ (0.4 : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hnonneg hratio 2
  calc _ = (((64 / Real.log 2) * (d * Real.log R)) / R ^ (0.4 : ℝ)) ^ 2 := by ring
    _ ≤ (R ^ (0.01 : ℝ) / R ^ (0.4 : ℝ)) ^ 2 := hsq
    _ = R ^ (-0.78 : ℝ) := by
      rw [← Real.rpow_sub hRp, ← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
      norm_num

/-- Convert the seed parameter decay to the harmonicity exponent. -/
theorem seed_sqrt_epsilon_le_rpow {R ε : ℝ} (hR : 0 < R)
    (hε : ε ≤ R ^ (-0.78 : ℝ)) :
    Real.sqrt (ε / 2) ≤ R ^ (-0.39 : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Real.rpow_nonneg hR.le _, ?_⟩
  have hp := Real.rpow_pos_of_pos hR (-0.78 : ℝ)
  have heq : (R ^ (-0.39 : ℝ)) ^ 2 = R ^ (-0.78 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  rw [heq]
  linarith

open scoped lp
variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The compatible seed and entropy time require only one volume bound and one
logarithmic scale inequality; cutoff and rounding conditions are discharged. -/
theorem exists_manuscript_seed_and_entropy_time_of_log (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) :
    ∃ hT : (S.erase 1).Nonempty, ∃ n : ℕ,
      R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy (S.erase 1) hT n -
        generatorEntropy (S.erase 1) hT (n - 1)) ≤ 40 * d ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ^ (-0.78 : ℝ) ∧
        ∃ φ : ℓ²(G, ℂ), RegularSeedProperties (S.erase 1) ε
          (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ) := by
  have hlog : 40 ≤ Real.log R := by have := Real.log_nonneg hd; linarith
  obtain ⟨hT, n, hn0, hn1, hn2, ε, hε, heps, φ, hk⟩ :=
    exists_manuscript_seed_and_entropy_time S hsym hgen hR hlog hd
      (manuscript_seed_scale_of_log hR hd hscale) hvol hproper
  exact ⟨hT, n, hn0, hn1, hn2, ε, hε,
    heps.trans (manuscript_seed_epsilon_le_rpow hR hd hscale), φ, hk⟩

noncomputable local instance seedScaleRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

omit [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The constructed regular seed has the claimed ambient harmonicity decay. -/
theorem RegularSeedProperties.laplacian_le_real_radius {S : Finset G} {ε R : ℝ}
    {k : ℓ²(G, ℂ)} (hk : RegularSeedProperties S ε k) (hR : 0 < R)
    (hε : ε ≤ R ^ (-0.78 : ℝ)) :
    ‖seedLaplacian (realRepresentation (rightRegular (𝕜 := ℂ))) S k‖ ≤
      R ^ (-0.39 : ℝ) := by
  have hnorm := (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hk.laplacian)).mpr hk.laplacian
  exact hnorm.trans (seed_sqrt_epsilon_le_rpow hR hε)

omit [DecidableEq G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Every vector in the faithful coefficient space obeys the manuscript's
function Laplacian bound, with no remaining cutoff constant. -/
theorem RegularSeedProperties.function_laplacian_le_real_radius {S : Finset G} {ε R : ℝ}
    {k : ℓ²(G, ℂ)} (hk : RegularSeedProperties S ε k) (hR : 0 < R)
    (hε : ε ≤ R ^ (-0.78 : ℝ))
    (v : coefficientSpace (realRepresentation (rightRegular (𝕜 := ℂ))) k) (x : G) :
    |coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) k v x - (S.card : ℝ)⁻¹ *
      ∑ s ∈ S, coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) k v (x * s)| ≤
        ‖v‖ * R ^ (-0.39 : ℝ) := by
  exact (hk.bounds v x).2.trans
    (mul_le_mul_of_nonneg_left (seed_sqrt_epsilon_le_rpow hR hε) (norm_nonneg _))

end Vtlean.Finitary
