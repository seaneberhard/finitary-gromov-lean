import Vtlean.Finitary.MultiscaleLocalityScale
import Vtlean.Finitary.SingleCollisionReal
import Vtlean.Finitary.OperatorBallCover
import Vtlean.Finitary.ProjectedEvaluation
import Vtlean.Finitary.VectorTranslatePacking
import Vtlean.Finitary.SmallGrowthDegree

/-! # Actual collision, original-metric derived subgroup and multiscale counting -/

open scoped commutatorElement

namespace Vtlean.Finitary

/-- The exponential lower-ball hypothesis strictly exceeds the actual
fixed-radius operator-cover count when the selected rank is positive. -/
theorem operator_cover_count_lt_of_exponential {D B : ℕ} (hD : 1 ≤ D)
    (hball : Real.exp (2001 * (D : ℝ) ^ 2) ≤ (B : ℝ)) :
    2001 ^ (D ^ 2) < B := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hpow : (2001 : ℝ) ^ (D ^ 2) < Real.exp (2001 * (D : ℝ) ^ 2) := by
    apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow, Real.log_exp]
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2001)
    push_cast
    nlinarith [sq_pos_of_pos hDp]
  exact_mod_cast hpow.trans_le hball

variable {G E : Type*} [Group G] [DecidableEq G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar locality guards give actual projected vector locality at the
selected new radius, with a strict margin for separated-image counting. -/
theorem projected_locality_at_multiscale_radius (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (k : E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (S T : Finset G) (hS : S.Nonempty) (hsymS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hsymT : ∀ t ∈ T, t⁻¹ ∈ T)
    (hgradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2)
    {R a κ W m δ : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hguards : MultiscaleLocalityGuards (R ^ a) (S.card : ℝ) W m δ)
    (hT : T ⊆ wordBall S ⌊W⌋₊)
    (hroom : ⌊W⌋₊ * ⌊R ^ (a * (1 - κ))⌋₊ + ⌊R ^ a / 2⌋₊ ≤ ⌊R ^ a⌋₊)
    (hqM : ⌊W⌋₊ ≤ ⌊R ^ a⌋₊)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (orthogonalOperator (ρ s))‖ ≤ δ)
    (hwitness : ∀ t ∈ T, ∃ x ∈ wordBall S ⌊W⌋₊, ∃ y ∈ wordBall S ⌊W⌋₊,
      ∃ g ∈ wordBall S ⌊W⌋₊, t = g * ⁅x, y⁆ * g⁻¹ ∧
        representationDisplacement ρ V x ≤ (R ^ a) ^ (-2.5 : ℝ) ∧
        representationDisplacement ρ V y ≤ (R ^ a) ^ (-2.5 : ℝ)) :
    ∀ h ∈ wordBall T ⌊R ^ (a * (1 - κ))⌋₊, ∀ x ∈ wordBall S ⌊R ^ a / 2⌋₊,
      ‖V.orthogonalProjectionOnto (ρ (h * x) k - k) -
        V.orthogonalProjectionOnto (ρ x k - k)‖ ≤ 1 / 4 := by
  have hRp : 0 < R := by linarith
  have hρ : 0 ≤ R ^ a := Real.rpow_nonneg hRp.le _
  have hτ : 0 ≤ (R ^ a) ^ (-2.5 : ℝ) := Real.rpow_nonneg hρ _
  have hqδ : (⌊W⌋₊ : ℝ) * δ ≤ (R ^ a) ^ (-2.5 : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le hW) hδ).trans hguards.conjugator
  have hN : (⌊R ^ (a * (1 - κ))⌋₊ : ℝ) ≤ R ^ a :=
    (Nat.floor_le (Real.rpow_nonneg hRp.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le hR (by nlinarith))
  have hM := Nat.floor_le hρ
  have hNM : (⌊R ^ (a * (1 - κ))⌋₊ : ℝ) * (⌊R ^ a⌋₊ : ℝ) ≤ (R ^ a) ^ (2 : ℕ) := by
    simpa only [pow_two] using mul_le_mul hN hM (Nat.cast_nonneg _) hρ
  intro h hh x hx
  have hlocal := projected_displacement_subgroup_locality ρ k V S T hS hsymS hsymT hgradient
    hT hroom hqM hδ hτ hqδ hleak hwitness hh hx
  apply hlocal.trans
  calc
    _ = (54 * Real.sqrt (S.card : ℝ) * (R ^ a) ^ (-2.5 : ℝ)) *
      ((⌊R ^ (a * (1 - κ))⌋₊ : ℝ) * (⌊R ^ a⌋₊ : ℝ)) := by ring
    _ ≤ (54 * Real.sqrt (S.card : ℝ) * (R ^ a) ^ (-2.5 : ℝ)) * (R ^ a) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    _ = 54 * (R ^ a) ^ (2 : ℕ) * Real.sqrt (S.card : ℝ) * (R ^ a) ^ (-2.5 : ℝ) := by ring
    _ ≤ _ := hguards.vector

/-- All other radius bounds transfer from the original volume at that radius. -/
theorem multiscale_wordBall_volume_transfer (S T : Finset G) {R a κ ω d : ℝ}
    (hR : 1 ≤ R) (hω : ω ≤ a * κ) (hT : T ⊆ wordBall S ⌊R ^ ω⌋₊)
    (hvol : ((wordBall S ⌊R ^ a⌋₊).card : ℝ) ≤ (R ^ a) ^ d) :
    ((wordBall T ⌊R ^ (a * (1 - κ))⌋₊).card : ℝ) ≤ (R ^ a) ^ d := by
  have hc := wordBall_card_le_of_short_generators hT (original_metric_other_room hR hω).2
  exact (show ((wordBall T ⌊R ^ (a * (1 - κ))⌋₊).card : ℝ) ≤
    ((wordBall S ⌊R ^ a⌋₊).card : ℝ) by exact_mod_cast hc).trans hvol

/-- The proved volume bounds give the actual degree update at the new radius,
including the inflation factor used by the checked scalar potential. -/
theorem multiscale_actual_degree_update (T : Finset G) {R a κ e : ℝ}
    (hR : 1 < R) (ha : 0 < a) (hκ : κ < 1)
    (hvol : ((wordBall T ⌊R ^ (a * (1 - κ))⌋₊).card : ℝ) ≤ (R ^ a) ^ e) :
    ballGrowthDegree T (R ^ (a * (1 - κ))) ≤ e / (1 - κ) := by
  have hRp : 0 < R := by linarith
  have hden : 1 - κ ≠ 0 := by linarith
  have hbase : 1 < R ^ (a * (1 - κ)) :=
    Real.one_lt_rpow hR (mul_pos ha (by linarith))
  have hcard : (0 : ℝ) < (wordBall T ⌊R ^ (a * (1 - κ))⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem T _⟩
  have hlog := Real.log_le_log hcard hvol
  rw [Real.log_rpow (Real.rpow_pos_of_pos hRp a), Real.log_rpow hRp] at hlog
  rw [ballGrowthDegree, div_le_iff₀ (Real.log_pos hbase), Real.log_rpow hRp]
  calc
    _ ≤ e * (a * Real.log R) := hlog
    _ = e / (1 - κ) * (a * (1 - κ) * Real.log R) := by
      field_simp [hden]

variable [CompleteSpace E] [MeasurableSpace G]

/-- From the actual selected packing projection and original word-ball inputs,
construct a nontrivial normal subgroup and its short normal derived subgroup.
All collision, recurrence, locality and translate-counting conditions are
proved internally from the two manuscript scales. -/
theorem exists_multiscale_collision_packing_subgroup (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] (I : Finset V)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    {R d C K a a₀ κ cut dⱼ : ℝ}
    (hpkg : GeometricTopPackage ρ S hS k ((R ^ a) ^ (6 : ℕ)) cut V)
    (hR : 1 ≤ R) (hL : 100000 ≤ Real.log R) (hd : 1 ≤ d) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (ha₀ : 0 < a₀) (ha₀a : a₀ ≤ a) (haub : a ≤ 0.1)
    (hκ : 0 < κ) (hκmax : κ ≤ 0.001) (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R)
    (hword : (2000000 / a₀) * Real.log (d * Real.log R) ^ 2 ≤ κ * Real.log R)
    (hlam : (C * d)⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k ((R ^ a) ^ (6 : ℕ))‖)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hlower : Real.exp (2001 * (Module.finrank ℝ V : ℝ) ^ 2) ≤
      ((wordBall S ⌊R ^ (a₀ * κ / 100 / 100)⌋₊).card : ℝ))
    (hI : I ⊆ projectedWordBallImage V ρ S ⌊R ^ a / 2⌋₊ k)
    (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 3 ≤ ‖u - v‖)
    (hsize : (R ^ a) ^ ((Module.finrank ℝ V : ℝ) / (2432 * K)) ≤ (I.card : ℝ))
    (hinner : ((wordBall S ⌊R ^ a⌋₊).card : ℝ) ≤ (R ^ a) ^ dⱼ) :
    ∃ A : Finset G,
      (Subgroup.closure (A : Set G)).Normal ∧ Subgroup.closure (A : Set G) ≠ ⊥ ∧
      IsPolycyclic ((Subgroup.closure (A : Set G)) ⧸
        derivedSeries (Subgroup.closure (A : Set G)) (originalMetricDepth R)) ∧
      ∃ T : Finset G,
        Subgroup.closure (T : Set G) =
          (derivedSeries (Subgroup.closure (A : Set G)) (originalMetricDepth R)).map
            (Subgroup.closure (A : Set G)).subtype ∧
        (Subgroup.closure (T : Set G)).Normal ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
        T ⊆ wordBall S ⌊R ^ (a₀ * κ / 100)⌋₊ ∧ T ⊆ wordBall S ⌊R ^ κ⌋₊ ∧
        ((wordBall T ⌊R ^ (1 - κ)⌋₊).card : ℝ) ≤ R ^ d ∧
        ((wordBall T ⌊R ^ (a * (1 - κ))⌋₊).card : ℝ) ≤
          (R ^ a) ^ (dⱼ - (Module.finrank ℝ V : ℝ) / (2432 * K)) ∧
        ∀ (b e : ℝ), a₀ ≤ b →
          ((wordBall S ⌊R ^ b⌋₊).card : ℝ) ≤ (R ^ b) ^ e →
          ((wordBall T ⌊R ^ (b * (1 - κ))⌋₊).card : ℝ) ≤ (R ^ b) ^ e := by
  classical
  let radius := R ^ a
  let ω := a₀ * κ / 100
  let w := R ^ (ω / 100)
  let W := R ^ ω
  let m := dyadicAnnuli R d + 1
  let ℓ := originalMetricDepth R
  let δ := 128 * Real.sqrt (S.card : ℝ) /
    (‖geometricWalkEnergy ρ S hS k (radius ^ (6 : ℕ))‖ ^ 2 * Real.sqrt (radius ^ (6 : ℕ)))
  let ν := 6 * δ * (W + (m : ℝ))
  have hRp : 0 < R := by linarith
  have hR1 : 1 < R := by
    by_contra h
    have heq : R = 1 := by linarith
    norm_num [heq] at hL
  have ha : 0 < a := ha₀.trans_le ha₀a
  have hr : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr hS
  obtain ⟨hω, hωmax, hlin⟩ := original_metric_word_scale_of_squared_log hd hL ha₀
    (ha₀a.trans haub) hκ hκmax hword
  obtain ⟨hmw, hcollisionRadius, hlength, hderivedRadius⟩ :=
    original_metric_word_budgets hR hd hL hω hωmax hlin
  have hwW : w ≤ W := Real.rpow_le_rpow_of_exponent_le hR (by dsimp only [ω]; nlinarith)
  have hmW : (m : ℝ) ≤ W := hmw.trans hwW
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  obtain ⟨hguards, hroom, hqM⟩ := multiscale_locality_guards_at_manuscript_radius
    hR hL hd hr hC hK ha₀ ha₀a haub hκ hκmax hrub hscale hword hlam
  have hleak : ∀ s ∈ S, ‖projectionLeakage V (orthogonalOperator (ρ s))‖ ≤ δ := hpkg.leakage
  obtain ⟨cover, hcoverCard, _, hcover⟩ := exists_fixed_operator_ball_cover (E := V)
  have hcard := operator_cover_count_lt_of_exponential hpkg.rank_pos hlower
  have hstrict := volume_lt_two_pow_box_depth hRp hvol
  have hcollisionSmall : 4 * w * δ ≤ 0.008 := by
    have h := mul_le_mul_of_nonneg_right hwW hδ
    linarith [hguards.collision]
  obtain ⟨A, hsymA, hshortA, hnormalA, hnontrivialA, hcontractA⟩ :=
    exists_nontrivial_normal_generators_unit_ball_cover ρ V S hsymS hgenS cover
      (Real.rpow_nonneg hRp.le _) hδ hcover (hcoverCard.trans_lt hcard) hleak
      hmw hcollisionRadius hstrict hcollisionSmall
  have hℓ : 0 < ℓ := (originalMetricDepth_bounds hL).1
  obtain ⟨_, hpoly, T, hT, hnormalT, hsymT, hshortT, hwitness⟩ :=
    exists_original_metric_derived_package ρ V S A hsymS hgenS hsymA hnormalA
      hℓ (by positivity : 0 ≤ 4 * w) (Real.rpow_nonneg hRp.le _) hδ hshortA
      hlength hderivedRadius hstrict hguards.recurrenceSmall hleak hcontractA
  have hentry : 0.25 * (0.04 : ℝ) ^ (2 ^ (ℓ - 1)) + 2 * ν ≤ radius ^ (-2.5 : ℝ) := by
    apply original_metric_terminal_entry_bound hR1 haub
    convert hguards.recurrence using 1; dsimp only [ν]; ring
  have hw' : ∀ t ∈ T, ∃ x ∈ wordBall S ⌊W⌋₊, ∃ y ∈ wordBall S ⌊W⌋₊,
      ∃ g ∈ wordBall S ⌊W⌋₊, t = g * ⁅x, y⁆ * g⁻¹ ∧
        representationDisplacement ρ V x ≤ radius ^ (-2.5 : ℝ) ∧
        representationDisplacement ρ V y ≤ radius ^ (-2.5 : ℝ) := by
    intro t ht
    obtain ⟨x, hx, y, hy, g, hg, heq, hxτ, hyτ⟩ := hwitness t ht
    exact ⟨x, hx, y, hy, g,
      wordBall_mono S ((show m - 1 ≤ m by omega).trans (Nat.le_floor hmW)) hg,
      heq, hxτ.trans hentry, hyτ.trans hentry⟩
  have hlocal := projected_locality_at_multiscale_radius ρ k V S T hS hsymS hsymT hpkg.gradient
    hR ha.le hκ.le (Real.rpow_nonneg hRp.le _) hδ hguards hshortT hroom hqM hleak hw'
  have hdrop := projected_wordBall_growth_drop_of_locality ρ k V S T I hshortT hI hroom
    (by norm_num : 2 * (1 / 4 : ℝ) < 3) hsep hlocal (Real.rpow_pos_of_pos hRp a) hsize hinner
  have hωκ : ω ≤ κ := by
    have ha₀ub : a₀ ≤ 0.1 := ha₀a.trans haub
    dsimp only [ω]; nlinarith
  have houter := multiscale_wordBall_volume_transfer S T hR
    (show ω ≤ 1 * κ by simpa using hωκ) hshortT (by simpa only [Real.rpow_one] using hvol)
  refine ⟨A, hnormalA, hnontrivialA, hpoly, T, hT, hnormalT, hsymT, hshortT,
    hshortT.trans (wordBall_mono S (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hR hωκ))), ?_, hdrop, ?_⟩
  · simpa only [one_mul, Real.rpow_one] using houter
  · intro b e hb hvolb
    apply multiscale_wordBall_volume_transfer S T hR _ hshortT hvolb
    have hbκ := mul_le_mul_of_nonneg_right hb hκ.le
    have hdiv : a₀ * κ / 100 ≤ a₀ * κ := by nlinarith only [mul_pos ha₀ hκ]
    exact hdiv.trans hbκ

end Vtlean.Finitary
