import Vtlean.Finitary.BallCutoff
import Vtlean.Finitary.ConvolutionEmbedding
import Vtlean.Finitary.CutoffScale

/-!
# A regular coefficient Hilbert space from finite-scale volume growth

This endpoint supplies the low-Rayleigh vector rather than assuming its
existence. It chooses a doubling annulus, builds the cutoff, removes the kernel,
and applies the continuous filter. The real coefficient functions are in `ℓ²`.
-/

namespace Vtlean.Finitary

open scoped lp InnerProductSpace

variable {G : Type*} [Group G] [DecidableEq G]

noncomputable local instance regularSeedRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

theorem filtered_ballCutoff_mem_l2 (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (i m : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℓ²(G, ℂ)) :
    Memℓp (coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ)))
      (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε
        (c • ballCutoff S hsym hgen i m)) z) 2 := by
  let φ := c • ballCutoff S hsym hgen i m
  have hfinite : l2FinitePart (wordBall S ((i + 1) * m)) (φ : G → ℂ) = φ := by
    apply l2FinitePart_eq
    intro x hx
    simp [φ, ballCutoff_support S hsym hgen i m hx]
  have h := filtered_real_coefficient_mem_l2 S (wordBall S ((i + 1) * m)) hS hsym hε z (φ : G → ℂ)
  rw [hfinite] at h
  exact h

/-- The proved analytic properties of a regular seed. This is an output package;
the existence theorem below constructs it from ball-volume hypotheses. -/
structure RegularSeedProperties (S : Finset G) (ε : ℝ) (f : ℓ²(G, ℂ)) : Prop where
  normalized : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖rightRegular s f - f‖ ^ 2 = 1
  laplacian : ‖seedLaplacian (realRepresentation (rightRegular (𝕜 := ℂ))) S f‖ ^ 2 ≤ ε / 2
  summable : ∀ z : ℓ²(G, ℂ),
    Memℓp (coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f z) 2
  bounds : ∀ (v : coefficientSpace (realRepresentation (rightRegular (𝕜 := ℂ))) f) (x : G),
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v (x * s) -
        coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v x) ^ 2 ≤ ‖v‖ ^ 2 ∧
    |coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v x - (S.card : ℝ)⁻¹ *
      ∑ s ∈ S, coefficientMap (realRepresentation (rightRegular (𝕜 := ℂ))) f v (x * s)| ≤
        ‖v‖ * Real.sqrt (ε / 2)

/-- A fully constructed normalized almost-harmonic seed, given the discrete
volume and nonexhaustion hypotheses. The remaining real-radius bookkeeping is
separate: here the width `m` and number of annuli `ℓ` are explicit integers. -/
theorem exists_regular_seed_of_wordBall_growth (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (ℓ m : ℕ) (hℓ : 0 < ℓ) (hm : 0 < m)
    (hvol : (wordBall S (ℓ * m)).card ≤ 2 ^ ℓ)
    (g : G) (hg : g ∉ wordBall S (ℓ * m + ℓ * m)) :
    let ε : ℝ := 4 * (1 / (m : ℝ)) ^ 2
    ∃ i < ℓ, ∃ c : ℝ, 0 < c ∧
      RegularSeedProperties S ε
        (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε
          (c • ballCutoff S hsym hgen i m)) := by
  dsimp only
  let ε : ℝ := 4 * (1 / (m : ℝ)) ^ 2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hε : 0 < ε := mul_pos (by norm_num) (sq_pos_of_pos (one_div_pos.mpr hm'))
  obtain ⟨i, hi, hd⟩ := exists_wordBall_doubling S ℓ m hℓ hvol
  have hsub : (i + 1) * m + (i + 1) * m ≤ ℓ * m + ℓ * m := by
    have := Nat.mul_le_mul_right m (show i + 1 ≤ ℓ by omega)
    omega
  have hg' : g ∉ wordBall S ((i + 1) * m + (i + 1) * m) :=
    fun h => hg (wordBall_mono S hsub h)
  obtain ⟨ψ, heq, horth, hray⟩ := exists_low_rayleigh_ballCutoff S hS hsym hgen i m hm hd g hg'
  obtain ⟨c, hc, henergy, hlap, hbounds⟩ := exists_normalized_coefficient_seed
    (rightRegular (𝕜 := ℂ)) S hS hsym hε (ballCutoff S hsym hgen i m) ψ heq horth hray
  refine ⟨i, hi, c, hc, ⟨henergy, hlap, ?_, hbounds⟩⟩
  intro z
  exact filtered_ballCutoff_mem_l2 S hS hsym hgen i m c hε z

/-- The analytic seed construction with a polynomial volume hypothesis and an
explicit `O((d log R/R)²)` filter parameter. The natural radius and elementary
scale separation are the only bookkeeping restrictions at this endpoint. -/
theorem exists_regular_seed_of_polynomial_growth (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (R : ℕ) (d : ℝ) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hscale : 8 * dyadicAnnuli R d ≤ R)
    (hvol : ((wordBall S R).card : ℝ) ≤ (R : ℝ) ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1024 / (Real.log 2) ^ 2) * (d * Real.log R / R) ^ 2 ∧
      ∃ i < dyadicAnnuli R d, ∃ c : ℝ, 0 < c ∧
        RegularSeedProperties S ε
          (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) S) ε
            (c • ballCutoff S hsym hgen i (R / (4 * dyadicAnnuli R d)))) := by
  let ℓ := dyadicAnnuli R d
  let m := R / (4 * ℓ)
  have hR' : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hℓ : 0 < ℓ := dyadicAnnuli_pos hR' (show 0 < d by linarith)
  have hv : (wordBall S R).card ≤ 2 ^ ℓ := by
    exact_mod_cast hvol.trans (polynomial_le_dyadic (by linarith : (0 : ℝ) < R) d)
  obtain ⟨g, hg⟩ := hproper
  obtain ⟨hm, hvol', hg'⟩ := cutoff_scale_inputs S R ℓ hℓ hscale hv g hg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨4 * (1 / (m : ℝ)) ^ 2, by positivity,
    cutoff_epsilon_polynomial_le R d hR hd hscale, ?_⟩
  exact exists_regular_seed_of_wordBall_growth S hS hsym hgen ℓ m hℓ hm hvol' g hg'

end Vtlean.Finitary
