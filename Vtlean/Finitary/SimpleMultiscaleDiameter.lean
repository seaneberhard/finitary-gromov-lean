import Vtlean.Finitary.SimpleMultiscaleGrowth

/-! # The uniform half-plus-epsilon diameter bound for finite simple groups -/

namespace Vtlean.Finitary

universe u

/-- The diameter consequence of the checked `2-η` growth theorem. Its constant
is uniform over groups and generating sets, including all small group sizes. -/
theorem finite_simple_diameter_half_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G] [DecidableEq G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
        (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) →
      (wordDiameter S hsym hgen : ℝ) ≤
        Real.exp (C * (Real.log (Nat.card G : ℝ)) ^ (0.5 + ε)) := by
  let η := ε / (1 + ε)
  have hden : 0 < 1 + ε := by linarith
  have hη : 0 < η := div_pos hε hden
  have hηmax : η < 1 := (div_lt_one hden).mpr (by linarith)
  have ha : 0 < 2 - η := by linarith
  let q := 1 / (2 - η)
  let s := 0.5 + ε
  have hηeq : η * (1 + ε) = ε := by dsimp only [η]; field_simp
  have hqs : q ≤ s := by
    apply (div_le_iff₀ ha).mpr
    dsimp only [s]
    nlinarith [mul_nonneg hη.le hε.le]
  obtain ⟨b, hb, hgrowth⟩ := finite_simple_log_growth_two_sub.{u} hη hηmax
  let C₀ := b ^ (-q) * (Real.log 2) ^ (q - s)
  refine ⟨max 1 C₀, le_max_left _ _, ?_⟩
  intro G _ _ _ _ S hsym hgen hnonab
  classical
  let := Fintype.ofFinite G
  have hcardNat : 2 ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    have h := Fintype.one_lt_card (α := G)
    omega
  have hcard : (2 : ℝ) ≤ Nat.card G := by exact_mod_cast hcardNat
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hY : Real.log 2 ≤ Real.log (Nat.card G : ℝ) := Real.log_le_log (by norm_num) hcard
  have hYp : 0 < Real.log (Nat.card G : ℝ) := hlog2.trans_le hY
  have hdiamNat : 1 ≤ wordDiameter S hsym hgen := wordDiameter_pos S hsym hgen
  have hdiam : (1 : ℝ) ≤ wordDiameter S hsym hgen := by exact_mod_cast hdiamNat
  have hDpos : (0 : ℝ) < wordDiameter S hsym hgen := by linarith
  have hlogD : 0 ≤ Real.log (wordDiameter S hsym hgen : ℝ) := Real.log_nonneg hdiam
  have hbound := hgrowth S hsym hgen hnonab (wordDiameter S hsym hgen) hdiam le_rfl
  norm_cast at hbound
  rw [Nat.floor_natCast, wordBall_card_diameter] at hbound
  have hroot := log_radius_le_of_log_growth hb ha hlogD hbound
  have hpower : (Real.log (Nat.card G : ℝ)) ^ q ≤
      (Real.log 2) ^ (q - s) * (Real.log (Nat.card G : ℝ)) ^ s := by
    have h := Real.rpow_le_rpow_of_nonpos hlog2 hY (by linarith : q - s ≤ 0)
    have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hYp.le s)
    have heq : (Real.log (Nat.card G : ℝ)) ^ (q - s) *
        (Real.log (Nat.card G : ℝ)) ^ s = (Real.log (Nat.card G : ℝ)) ^ q := by
      rw [← Real.rpow_add hYp]
      congr 1
      ring
    simpa only [heq] using h'
  have hlog : Real.log (wordDiameter S hsym hgen : ℝ) ≤
      max 1 C₀ * (Real.log (Nat.card G : ℝ)) ^ s := by
    calc
      _ ≤ b ^ (-q) * (Real.log (Nat.card G : ℝ)) ^ q := hroot
      _ ≤ b ^ (-q) * ((Real.log 2) ^ (q - s) * (Real.log (Nat.card G : ℝ)) ^ s) :=
        mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg hb.le _)
      _ = C₀ * (Real.log (Nat.card G : ℝ)) ^ s := by dsimp only [C₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hYp.le s)
  simpa only [Real.exp_log hDpos] using Real.exp_le_exp.mpr hlog

end Vtlean.Finitary
