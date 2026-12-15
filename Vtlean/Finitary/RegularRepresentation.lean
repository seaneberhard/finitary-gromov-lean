import Mathlib.Analysis.InnerProductSpace.l2Space
import Vtlean.Finitary.SeedSpace

/-!
# The regular Hilbert representation

The source action is right translation, `ρ g f x = f (x * g)`.
Left translation commutes with it. Both actions are defined on the full Hilbert
space, without a countability or finiteness assumption on the group.
-/

namespace Vtlean.Finitary

open scoped lp InnerProductSpace ENNReal

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Pullback along a permutation is a linear isometry on the Hilbert sum. -/
noncomputable def l2Reindex (e : ι ≃ ι) : ℓ²(ι, 𝕜) ≃ₗᵢ[𝕜] ℓ²(ι, 𝕜) where
  toFun f := ⟨fun i => f (e i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.summable_iff).mpr ((lp.memℓp f).summable (by norm_num)))⟩
  invFun f := ⟨fun i => f (e.symm i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.symm.summable_iff).mpr ((lp.memℓp f).summable (by norm_num)))⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_add' f h := by ext i; rfl
  map_smul' c f := by ext i; rfl
  norm_map' f := by
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
      (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
    rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    exact e.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem l2Reindex_apply (e : ι ≃ ι) (f : ℓ²(ι, 𝕜)) (i : ι) :
    l2Reindex e f i = f (e i) := rfl

variable {G : Type*}

/-- The canonical finite-support approximation. -/
noncomputable def l2FinitePart (T : Finset G) (z : G → 𝕜) : ℓ²(G, 𝕜) := by
  classical
  exact ∑ y ∈ T, lp.single 2 y (z y)

@[simp] theorem l2FinitePart_apply [DecidableEq G] (T : Finset G) (z : G → 𝕜) (x : G) :
    l2FinitePart T z x = if x ∈ T then z x else 0 := by
  classical
  simp only [l2FinitePart, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
    Finset.sum_pi_single]
  split_ifs <;> rfl

theorem l2FinitePart_norm_le (T : Finset G) (z : ℓ²(G, 𝕜)) :
    ‖l2FinitePart T z‖ ≤ ‖z‖ := by
  classical
  apply lp.norm_mono (by norm_num)
  intro x
  by_cases hx : x ∈ T <;> simp [hx]

theorem l2FinitePart_eq (T : Finset G) (z : ℓ²(G, 𝕜))
    (hsupp : ∀ x ∉ T, z x = 0) : l2FinitePart T z = z := by
  classical
  ext x
  by_cases hx : x ∈ T <;> simp [hx, hsupp]

theorem l2FinitePart_norm_sq (T : Finset G) (z : G → 𝕜) :
    ‖l2FinitePart T z‖ ^ 2 = ∑ x ∈ T, ‖z x‖ ^ 2 := by
  classical
  simpa [l2FinitePart] using lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z T

variable [Group G]

/-- The right regular representation, with the manuscript's multiplication convention. -/
noncomputable def rightRegular : G →* ℓ²(G, 𝕜) ≃ₗᵢ[𝕜] ℓ²(G, 𝕜) where
  toFun g := l2Reindex (Equiv.mulRight g)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

@[simp] theorem rightRegular_apply (g : G) (f : ℓ²(G, 𝕜)) (x : G) :
    rightRegular g f x = f (x * g) := rfl

/-- Left translations provide the commuting convolution operators. -/
noncomputable def leftRegular : G →* ℓ²(G, 𝕜) ≃ₗᵢ[𝕜] ℓ²(G, 𝕜) where
  toFun g := l2Reindex (Equiv.mulLeft g⁻¹)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp

@[simp] theorem leftRegular_apply (g : G) (f : ℓ²(G, 𝕜)) (x : G) :
    leftRegular g f x = f (g⁻¹ * x) := rfl

theorem left_right_regular_commute (g h : G) (f : ℓ²(G, 𝕜)) :
    leftRegular g (rightRegular h f) = rightRegular h (leftRegular g f) := by
  ext x
  simp [mul_assoc]

omit [Group G] in
/-- Disjoint supports are orthogonal in the full Hilbert sum. -/
theorem l2_inner_eq_zero_of_disjoint (f h : ℓ²(G, 𝕜))
    (hdisjoint : ∀ x, f x = 0 ∨ h x = 0) : ⟪f, h⟫_𝕜 = 0 := by
  rw [lp.inner_eq_tsum]
  trans ∑' _ : G, (0 : 𝕜)
  · apply tsum_congr
    intro x
    rcases hdisjoint x with hx | hx <;> simp [hx]
  · simp

theorem rightRegular_orthogonal_of_disjoint (g : G) (f : ℓ²(G, 𝕜))
    (hdisjoint : ∀ x, f x = 0 ∨ f (x * g) = 0) :
    ⟪f, rightRegular g f⟫_𝕜 = 0 :=
  l2_inner_eq_zero_of_disjoint f (rightRegular g f) hdisjoint

end Vtlean.Finitary
