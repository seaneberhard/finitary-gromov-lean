import Vtlean.Finitary.InductionGrowthTransport
import Vtlean.Finitary.NonexhaustionGrowth
import Vtlean.Finitary.PackingTimeLadder

/-! # Actual multiscale ball bounds and their transport -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

/-- The outer and every inner bound refer to the same actual generating set. -/
def MultiscaleGrowthBounds (S : Finset G) (R e : ℝ) (q : ℕ → ℝ) (n : ℕ) : Prop :=
  ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ e ∧
    ∀ j < n, ((wordBall S ⌊packingLadderRadius R j⌋₊).card : ℝ) ≤
      (packingLadderRadius R j) ^ q j

/-- The selected coordinate loses the actual rank drop before radius inflation. -/
noncomputable def multiscaleUpdatedDegree (q : ℕ → ℝ) (i : ℕ) (δ κ : ℝ) : ℕ → ℝ :=
  fun j => (q j - if j = i then δ else 0) / (1 - κ)

/-- The original outer volume bound supplies the initial inner coordinates
`q_j=d/a_j` by ball inclusion, with the exact reciprocal exponents. -/
theorem multiscale_initial_growth_bounds (S : Finset G) {R d : ℝ} (hR : 1 ≤ R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) (n : ℕ) :
    MultiscaleGrowthBounds S R d (fun j => d / packingRadiusExponent j) n := by
  refine ⟨hvol, ?_⟩
  intro j _
  have ha := (packingRadiusExponent_bounds j).1
  have hrad : packingLadderRadius R j ≤ R := by
    dsimp only [packingLadderRadius]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (show packingRadiusExponent j ≤ 1 by linarith [(packingRadiusExponent_bounds j).2])
  have hc : ((wordBall S ⌊packingLadderRadius R j⌋₊).card : ℝ) ≤
      (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_le_card (wordBall_mono S (Nat.floor_mono hrad))
  have heq : (packingLadderRadius R j) ^ (d / packingRadiusExponent j) = R ^ d := by
    dsimp only [packingLadderRadius]
    rw [← Real.rpow_mul (by linarith : 0 ≤ R)]
    congr 1
    field_simp
  rw [heq]
  exact hc.trans hvol

theorem multiscale_growth_bounds_subset {S T : Finset G} (hTS : T ⊆ S)
    {R e : ℝ} {q : ℕ → ℝ} {n : ℕ} (h : MultiscaleGrowthBounds S R e q n) :
    MultiscaleGrowthBounds T R e q n := by
  have hc (r : ℕ) : ((wordBall T r).card : ℝ) ≤ (wordBall S r).card := by
    exact_mod_cast Finset.card_le_card (wordBall_subset_of_generators_subset hTS r)
  exact ⟨(hc _).trans h.1, fun j hj => (hc _).trans (h.2 j hj)⟩

theorem multiscale_growth_bounds_image (f : G →* H) (S : Finset G)
    {R e : ℝ} {q : ℕ → ℝ} {n : ℕ} (h : MultiscaleGrowthBounds S R e q n) :
    MultiscaleGrowthBounds (S.image f) R e q n := by
  have hc (r : ℕ) : ((wordBall (S.image f) r).card : ℝ) ≤ (wordBall S r).card := by
    rw [← wordBall_image]
    exact_mod_cast Finset.card_image_le
  exact ⟨(hc _).trans h.1, fun j hj => (hc _).trans (h.2 j hj)⟩

/-- Quotient passage retains generation and all coordinates simultaneously. -/
theorem multiscale_growth_bounds_surjective_image (f : G →* H)
    (hf : Function.Surjective f) (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R e : ℝ} {q : ℕ → ℝ} {n : ℕ} (h : MultiscaleGrowthBounds S R e q n) :
    (∀ s ∈ S.image f, s⁻¹ ∈ S.image f) ∧
      Subgroup.closure (S.image f : Set H) = ⊤ ∧
      MultiscaleGrowthBounds (S.image f) R e q n := by
  refine ⟨?_, ?_, multiscale_growth_bounds_image f S h⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨t⁻¹, hsym t ht, map_inv f t⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective f hf]

/-- Viewing the generated subgroup as the running group preserves every ball,
and hence every inner and outer coordinate without any radius loss. -/
theorem exists_subgroup_generators_preserving_multiscale_growth (K : Subgroup G)
    (T : Finset G) (hgen : Subgroup.closure (T : Set G) = K)
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) {R e : ℝ} {q : ℕ → ℝ} {n : ℕ}
    (h : MultiscaleGrowthBounds T R e q n) :
    ∃ U : Finset K, (∀ u ∈ U, u⁻¹ ∈ U) ∧ Subgroup.closure (U : Set K) = ⊤ ∧
      U.image K.subtype = T ∧ MultiscaleGrowthBounds U R e q n := by
  obtain ⟨U, hsymU, hgenU, himage, hballs⟩ :=
    exists_subgroup_generators_preserving_balls K T hgen hsym
  refine ⟨U, hsymU, hgenU, himage, ?_⟩
  exact ⟨by simpa only [(hballs _).2] using h.1,
    fun j hj => by simpa only [(hballs _).2] using h.2 j hj⟩

/-- Exact cancellation of radius inflation, also for negative upper degrees. -/
theorem multiscale_rescaled_power {R a v κ : ℝ} (hR : 0 < R) (hκ : κ < 1) :
    ((R ^ (1 - κ)) ^ a) ^ (v / (1 - κ)) = (R ^ a) ^ v := by
  rw [← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le]
  congr 1
  field_simp [show 1 - κ ≠ 0 by linarith]

/-- The constructed volume drop gives the literal manuscript coordinate
update at the new radius; no replacement ball or degree is introduced. -/
theorem multiscale_growth_bounds_step (T : Finset G) {R e δ κ : ℝ}
    {q : ℕ → ℝ} {n i : ℕ} (hR : 0 < R) (hκ : κ < 1)
    (houter : ((wordBall T ⌊R ^ (1 - κ)⌋₊).card : ℝ) ≤ R ^ e)
    (hdrop : ((wordBall T ⌊R ^ (packingRadiusExponent i * (1 - κ))⌋₊).card : ℝ) ≤
      (packingLadderRadius R i) ^ (q i - δ))
    (hother : ∀ j < n,
      ((wordBall T ⌊R ^ (packingRadiusExponent j * (1 - κ))⌋₊).card : ℝ) ≤
        (packingLadderRadius R j) ^ q j) :
    MultiscaleGrowthBounds T (R ^ (1 - κ)) (e / (1 - κ))
      (multiscaleUpdatedDegree q i δ κ) n := by
  refine ⟨?_, ?_⟩
  · have heq := multiscale_rescaled_power (a := 1) (v := e) hR hκ
    simp only [Real.rpow_one] at heq
    simpa only [heq] using houter
  · intro j hj
    have hrad : packingLadderRadius (R ^ (1 - κ)) j =
        R ^ (packingRadiusExponent j * (1 - κ)) := by
      dsimp only [packingLadderRadius]
      rw [← Real.rpow_mul hR.le, mul_comm]
    have heq := multiscale_rescaled_power (a := packingRadiusExponent j)
      (v := q j - if j = i then δ else 0) hR hκ
    change _ ≤ ((R ^ (1 - κ)) ^ packingRadiusExponent j) ^
      ((q j - if j = i then δ else 0) / (1 - κ))
    rw [heq, hrad]
    by_cases hji : j = i
    · subst j
      simpa only [ite_true, packingLadderRadius] using hdrop
    · simpa only [hji, ite_false, sub_zero, packingLadderRadius] using hother j hj

/-- Actual positive-radius ball bounds cannot have negative upper degrees. -/
theorem degree_nonneg_of_wordBall_bound (S : Finset G) {r v : ℝ} (hr : 1 < r)
    (hvol : ((wordBall S ⌊r⌋₊).card : ℝ) ≤ r ^ v) : 0 ≤ v := by
  have hc : (1 : ℝ) ≤ (wordBall S ⌊r⌋₊).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, wordBall_one_mem S _⟩
  have hlog := Real.log_le_log (by linarith : 0 < ((wordBall S ⌊r⌋₊).card : ℝ)) hvol
  rw [Real.log_rpow (by linarith : 0 < r)] at hlog
  have hlogr := Real.log_pos hr
  have hlogc := Real.log_nonneg hc
  by_contra h
  have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge h) hlogr
  linarith

theorem multiscale_growth_degrees_nonneg (S : Finset G) {R e : ℝ}
    {q : ℕ → ℝ} {n : ℕ} (hR : 1 < R) (h : MultiscaleGrowthBounds S R e q n) :
    0 ≤ e ∧ ∀ j < n, 0 ≤ q j := by
  refine ⟨degree_nonneg_of_wordBall_bound S hR h.1, ?_⟩
  intro j hj
  apply degree_nonneg_of_wordBall_bound S _ (h.2 j hj)
  exact Real.one_lt_rpow hR (packingRadiusExponent_bounds j).1

/-- Analytic-radius nonexhaustion gives strict lower bounds for every actual
inner degree, the terminal positivity needed by the scalar potential. -/
theorem multiscale_inner_degrees_gt_one (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R e : ℝ} {q : ℕ → ℝ} {n : ℕ} (hR : 1 ≤ R)
    (h : MultiscaleGrowthBounds S R e q n)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) :
    ∀ j < n, 1 < q j := by
  intro j hj
  apply one_lt_degree_of_nonexhaustion S hsym hgen
    (Real.one_le_rpow hR (packingRadiusExponent_bounds j).1.le) (h.2 j hj)
  obtain ⟨g, hg⟩ := hproper
  refine ⟨g, fun hx => hg (wordBall_mono S ?_ hx)⟩
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith [(packingRadiusExponent_bounds j).2])

end Vtlean.Finitary
