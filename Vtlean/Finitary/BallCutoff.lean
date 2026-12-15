import Vtlean.Finitary.WordBalls
import Vtlean.Finitary.RegularRepresentation
import Vtlean.Finitary.KernelRemoval

/-!
# A finitely supported low-energy ball cutoff

The ramp equals one on `B(i*m)` and vanishes at radius `(i+1)*m`.
Integer word length makes each generator difference supported in the outer ball,
so the sharp support count is retained without enlarging the ball.
-/

namespace Vtlean.Finitary

open scoped lp InnerProductSpace ENNReal

noncomputable def ballRamp (i m n : ℕ) : ℝ :=
  min 1 (max 0 ((i + 1 : ℕ) - (n : ℝ) / m))

theorem ballRamp_one (i m n : ℕ) (hm : 0 < m) (hn : n ≤ i * m) : ballRamp i m n = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : (n : ℝ) / m ≤ i := (div_le_iff₀ hm').mpr (by exact_mod_cast hn)
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

theorem ballRamp_zero (i m n : ℕ) (hm : 0 < m) (hn : (i + 1) * m ≤ n) :
    ballRamp i m n = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) / m :=
    (le_div_iff₀ hm').mpr (by exact_mod_cast hn)
  unfold ballRamp
  rw [max_eq_left (sub_nonpos.mpr hfrac)]
  norm_num

theorem ballRamp_step (i m n k : ℕ) (hm : 0 < m) (hnk : n ≤ k + 1) (hkn : k ≤ n + 1) :
    |ballRamp i m n - ballRamp i m k| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hclamp (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 a) 1 (max 0 b)
    have h2 := abs_max_sub_max_le_max (0 : ℝ) a 0 b
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 a - max 0 b))] at h1
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at h2
    exact h1.trans h2
  apply (hclamp _ _).trans
  apply abs_le.mpr
  have h1 := div_le_div_of_nonneg_right (show (n : ℝ) ≤ k + 1 by exact_mod_cast hnk) hm'.le
  have h2 := div_le_div_of_nonneg_right (show (k : ℝ) ≤ n + 1 by exact_mod_cast hkn) hm'.le
  rw [add_div] at h1 h2
  constructor <;> linarith

variable {G : Type*} [Group G] [DecidableEq G]

noncomputable def ballCutoff (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) : ℓ²(G, ℂ) :=
  l2FinitePart (wordBall S ((i + 1) * m)) (fun x => (ballRamp i m (wordLength S hsym hgen x) : ℂ))

theorem ballCutoff_apply (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m) (x : G) :
    ballCutoff S hsym hgen i m x = (ballRamp i m (wordLength S hsym hgen x) : ℂ) := by
  simp only [ballCutoff, l2FinitePart_apply]
  split_ifs with hx
  · rfl
  · have hn := (wordLength_le_iff S hsym hgen x ((i + 1) * m)).not.mpr hx
    rw [ballRamp_zero i m _ hm (by omega), Complex.ofReal_zero]

theorem ballCutoff_ne_zero (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m) :
    ballCutoff S hsym hgen i m ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : ℓ²(G, ℂ) => f 1) h
  simp [ballCutoff_apply S hsym hgen i m hm, ballRamp_one i m 0 hm (Nat.zero_le _)] at h1

theorem ballCutoff_support (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) {x : G}
    (hx : x ∉ wordBall S ((i + 1) * m)) : ballCutoff S hsym hgen i m x = 0 := by
  simp [ballCutoff, hx]

theorem ballCutoff_norm_sq_ge (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m) :
    ((wordBall S (i * m)).card : ℝ) ≤ ‖ballCutoff S hsym hgen i m‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (ballCutoff S hsym hgen i m) (wordBall S (i * m))
  have hval : ∀ x ∈ wordBall S (i * m), ballCutoff S hsym hgen i m x = 1 := by
    intro x hx
    rw [ballCutoff_apply S hsym hgen i m hm,
      ballRamp_one i m _ hm ((wordLength_le_iff S hsym hgen x _).mpr hx), Complex.ofReal_one]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hsum : ∑ x ∈ wordBall S (i * m), ‖ballCutoff S hsym hgen i m x‖ ^ 2 =
      ((wordBall S (i * m)).card : ℝ) := by
    trans ∑ _x ∈ wordBall S (i * m), (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro x hx
      simp [hval x hx]
    · simp
  rwa [hsum] at h

theorem ballCutoff_difference_bound (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m)
    {s : G} (hs : s ∈ S) (x : G) :
    ‖(rightRegular s (ballCutoff S hsym hgen i m) - ballCutoff S hsym hgen i m) x‖ ≤
      1 / (m : ℝ) := by
  obtain ⟨h1, h2⟩ := wordLength_step_bounds S hsym hgen x hs
  simpa [ballCutoff_apply S hsym hgen i m hm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using ballRamp_step i m _ _ hm h1 h2

theorem ballCutoff_difference_support (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m)
    {s : G} (hs : s ∈ S) {x : G} (hx : x ∉ wordBall S ((i + 1) * m)) :
    (rightRegular s (ballCutoff S hsym hgen i m) - ballCutoff S hsym hgen i m) x = 0 := by
  have hlen := (wordLength_le_iff S hsym hgen x _).not.mpr hx
  have hstep := (wordLength_step_bounds S hsym hgen x hs).2
  have hz : ballCutoff S hsym hgen i m (x * s) = 0 := by
    rw [ballCutoff_apply S hsym hgen i m hm, ballRamp_zero i m _ hm (by omega)]
    rfl
  simp [ballCutoff_support S hsym hgen i m hx, hz]

theorem ballCutoff_difference_norm_sq (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (i m : ℕ) (hm : 0 < m)
    {s : G} (hs : s ∈ S) :
    ‖rightRegular s (ballCutoff S hsym hgen i m) - ballCutoff S hsym hgen i m‖ ^ 2 ≤
      ((wordBall S ((i + 1) * m)).card : ℝ) * (1 / (m : ℝ)) ^ 2 := by
  let w := rightRegular s (ballCutoff S hsym hgen i m) - ballCutoff S hsym hgen i m
  have heq := l2FinitePart_eq (wordBall S ((i + 1) * m)) w
    (fun _ hx => ballCutoff_difference_support S hsym hgen i m hm hs hx)
  have hnorm := l2FinitePart_norm_sq (wordBall S ((i + 1) * m)) (w : G → ℂ)
  rw [heq] at hnorm
  rw [hnorm]
  calc ∑ x ∈ wordBall S ((i + 1) * m), ‖w x‖ ^ 2
      ≤ ∑ _x ∈ wordBall S ((i + 1) * m), (1 / (m : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        exact pow_le_pow_left₀ (norm_nonneg _) (ballCutoff_difference_bound S hsym hgen i m hm hs x) 2
    _ = _ := by simp

noncomputable local instance ballCutoffRealInner : InnerProductSpace ℝ ℓ²(G, ℂ) :=
  InnerProductSpace.rclikeToReal ℂ ℓ²(G, ℂ)

/-- The exact outer-ball energy count in the manuscript. -/
theorem ballCutoff_energy_le (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (i m : ℕ) (hm : 0 < m) :
    let φ := ballCutoff S hsym hgen i m
    2 * (⟪representationLaplacian (rightRegular (𝕜 := ℂ)) S φ, φ⟫_ℂ).re ≤
      ((wordBall S ((i + 1) * m)).card : ℝ) * (1 / (m : ℝ)) ^ 2 := by
  intro φ
  have he := seed_energy_identity (realRepresentation (rightRegular (𝕜 := ℂ))) S hS φ
  rw [← representationLaplacian_apply, real_inner_eq_re_inner ℂ] at he
  change _ = 2 * (⟪representationLaplacian (rightRegular (𝕜 := ℂ)) S φ, φ⟫_ℂ).re at he
  rw [← he]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hsum := Finset.sum_le_sum (fun s hs => ballCutoff_difference_norm_sq S hsym hgen i m hm hs)
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  simpa [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hc] using h

/-- Local doubling turns the support count into a Rayleigh bound. -/
theorem ballCutoff_rayleigh_le (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (i m : ℕ) (hm : 0 < m)
    (hdouble : (wordBall S ((i + 1) * m)).card ≤ 2 * (wordBall S (i * m)).card) :
    let φ := ballCutoff S hsym hgen i m
    (⟪representationLaplacian (rightRegular (𝕜 := ℂ)) S φ, φ⟫_ℂ).re ≤
      (1 / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
  intro φ
  have he := ballCutoff_energy_le S hS hsym hgen i m hm
  have hn := ballCutoff_norm_sq_ge S hsym hgen i m hm
  have hd : ((wordBall S ((i + 1) * m)).card : ℝ) ≤ 2 * (wordBall S (i * m)).card := by
    exact_mod_cast hdouble
  have hmul := mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left hn (by norm_num)))
    (sq_nonneg (1 / (m : ℝ)))
  dsimp only at he
  change _ ≤ _ * ‖φ‖ ^ 2
  nlinarith

/-- The low-Rayleigh vector now exists for the concrete regular representation.
Only local doubling and a point outside the doubled support ball are inputs. -/
theorem exists_low_rayleigh_ballCutoff (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (i m : ℕ) (hm : 0 < m)
    (hdouble : (wordBall S ((i + 1) * m)).card ≤ 2 * (wordBall S (i * m)).card)
    (g : G) (hg : g ∉ wordBall S ((i + 1) * m + (i + 1) * m)) :
    let A := representationLaplacian (rightRegular (𝕜 := ℂ)) S
    let φ := ballCutoff S hsym hgen i m
    ∃ ψ : ℓ²(G, ℂ), A φ = A ψ ∧ (∀ z, A z = 0 → ⟪z, ψ⟫_ℂ = 0) ∧
      (⟪A ψ, ψ⟫_ℂ).re < (4 * (1 / (m : ℝ)) ^ 2) * ‖ψ‖ ^ 2 := by
  intro A φ
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg (representationLaplacian_nonneg _ S hS hsym)
  have hfix : ∀ z : ℓ²(G, ℂ), A z = 0 → rightRegular g z = z := by
    intro z hz
    exact representation_kernel_fixed_closure _ S hS z hz (hgen ▸ Subgroup.mem_top g)
  have horth : ⟪φ, rightRegular g φ⟫_ℂ = 0 := by
    apply rightRegular_orthogonal_of_disjoint
    intro x
    rcases wordBall_disjoint_translate S hsym hg x with hx | hx
    · exact Or.inl (ballCutoff_support S hsym hgen i m hx)
    · exact Or.inr (ballCutoff_support S hsym hgen i m hx)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact exists_low_rayleigh_of_disjoint_translate A hA (rightRegular g) hfix φ
    (ballCutoff_ne_zero S hsym hgen i m hm) horth (sq_nonneg (1 / (m : ℝ)))
    (by nlinarith [sq_pos_of_pos (one_div_pos.mpr hm')])
    (ballCutoff_rayleigh_le S hS hsym hgen i m hm hdouble)

end Vtlean.Finitary
