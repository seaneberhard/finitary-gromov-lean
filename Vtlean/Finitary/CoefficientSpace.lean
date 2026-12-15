import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hilbert space of coefficient functions

The Hilbert space is `(ker T)ᗮ` in the source Hilbert space. Its function norm is
therefore the quotient norm, not an inherited norm on a function space. This
construction is valid without a finite-dimensionality assumption.
-/

namespace Vtlean.Finitary

open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real coefficient function of a vector. -/
noncomputable def coefficientMap (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) : E →ₗ[ℝ] (G → ℝ) where
  toFun v x := ⟪v, ρ x f⟫_ℝ
  map_add' u v := by ext x; exact inner_add_left _ _ _
  map_smul' c v := by ext x; exact real_inner_smul_left _ _ _

noncomputable def coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) : Submodule ℝ E :=
  (coefficientMap ρ f).kerᗮ

instance [CompleteSpace E] (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) :
    CompleteSpace (coefficientSpace ρ f) := by
  unfold coefficientSpace
  infer_instance

theorem coefficientMap_translate (ρ : G →* E ≃ₗᵢ[ℝ] E) (f v : E) (g x : G) :
    coefficientMap ρ f (ρ g v) x = coefficientMap ρ f v (g⁻¹ * x) := by
  change ⟪ρ g v, ρ x f⟫_ℝ = ⟪v, ρ (g⁻¹ * x) f⟫_ℝ
  rw [LinearIsometryEquiv.inner_map_eq_flip, map_mul, map_inv]
  rfl

theorem coefficientKernel_invariant (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) (g : G) {v : E}
    (hv : v ∈ (coefficientMap ρ f).ker) : ρ g v ∈ (coefficientMap ρ f).ker := by
  change coefficientMap ρ f (ρ g v) = 0
  ext x
  rw [coefficientMap_translate]
  exact congrFun hv (g⁻¹ * x)

theorem coefficientSpace_invariant (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) (g : G) {v : E}
    (hv : v ∈ coefficientSpace ρ f) : ρ g v ∈ coefficientSpace ρ f := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  have hi : ρ (g⁻¹) z ∈ (coefficientMap ρ f).ker := coefficientKernel_invariant ρ f _ hz
  have h := (Submodule.mem_orthogonal _ _).mp hv _ hi
  rw [← (ρ g).inner_map_map (ρ (g⁻¹) z) v] at h
  simpa [← mul_apply_eq_comp, ← map_mul] using h

/-- The seed represents evaluation at the identity and lies in the source complement. -/
theorem seed_mem_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) :
    f ∈ coefficientSpace ρ f := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  have h := congrFun hz 1
  simpa [coefficientMap] using h

/-- Faithful realization as functions: no quotient or completion ambiguity remains. -/
theorem coefficientMap_injective (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) :
    Function.Injective (fun v : coefficientSpace ρ f => coefficientMap ρ f v) := by
  intro u v huv
  change coefficientMap ρ f (u : E) = coefficientMap ρ f (v : E) at huv
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hker : (u : E) - v ∈ (coefficientMap ρ f).ker := by
    change coefficientMap ρ f ((u : E) - v) = 0
    rw [map_sub, huv, sub_self]
  have horth := (coefficientSpace ρ f).sub_mem u.property v.property
  have hzero := (Submodule.mem_orthogonal _ _).mp horth _ hker
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hzero

theorem coefficientKernel_closed (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) :
    IsClosed ((coefficientMap ρ f).ker : Set E) := by
  have heq : ((coefficientMap ρ f).ker : Set E) = ⋂ x : G, {v : E | ⟪v, ρ x f⟫_ℝ = 0} := by
    ext v
    simp [LinearMap.mem_ker, funext_iff, coefficientMap]
  rw [heq]
  exact isClosed_iInter (fun x => isClosed_eq (by fun_prop) continuous_const)

/-- Every coefficient function has a representative in the Hilbert space. -/
theorem exists_coefficient_representative [CompleteSpace E]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (f z : E) :
    ∃ v : coefficientSpace ρ f, coefficientMap ρ f v = coefficientMap ρ f z := by
  let K := (coefficientMap ρ f).ker
  let : CompleteSpace K := (coefficientKernel_closed ρ f).completeSpace_coe
  let p := K.orthogonalProjectionOnto z
  have hp : coefficientMap ρ f (p : E) = 0 := p.property
  refine ⟨⟨z - p, K.sub_starProjection_mem_orthogonal z⟩, ?_⟩
  change coefficientMap ρ f (z - p) = coefficientMap ρ f z
  rw [map_sub, hp, sub_zero]

/-- The chosen representative minimizes the source norm among all preimages.
Consequently its norm is exactly the quotient norm stipulated in the manuscript. -/
theorem coefficient_norm_minimal (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E)
    (v : coefficientSpace ρ f) (z : E)
    (hz : coefficientMap ρ f z = coefficientMap ρ f v) : ‖v‖ ≤ ‖z‖ := by
  have hker : z - v ∈ (coefficientMap ρ f).ker := by
    change coefficientMap ρ f (z - v) = 0
    rw [map_sub, hz, sub_self]
  have horth : ⟪(v : E), z - v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hker v.property
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v : E) (z - v) horth
  rw [add_sub_cancel] at hp
  change ‖(v : E)‖ ≤ ‖z‖
  nlinarith [norm_nonneg (v : E), norm_nonneg z, sq_nonneg ‖z - v‖]

/-- The orthogonal action on the Hilbert space of coefficient functions. -/
noncomputable def coefficientAction (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) (g : G) :
    coefficientSpace ρ f ≃ₗᵢ[ℝ] coefficientSpace ρ f where
  toFun v := ⟨ρ g v, coefficientSpace_invariant ρ f g v.property⟩
  invFun v := ⟨ρ (g⁻¹) v, coefficientSpace_invariant ρ f (g⁻¹) v.property⟩
  left_inv v := by
    apply Subtype.ext
    simp
  right_inv v := by
    apply Subtype.ext
    simp
  map_add' u v := by apply Subtype.ext; exact map_add (ρ g) (u : E) (v : E)
  map_smul' c v := by apply Subtype.ext; exact map_smul (ρ g) c (v : E)
  norm_map' v := (ρ g).norm_map v

theorem coefficientAction_translate (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E)
    (g x : G) (v : coefficientSpace ρ f) :
    coefficientMap ρ f (coefficientAction ρ f g v) x = coefficientMap ρ f v (g⁻¹ * x) :=
  coefficientMap_translate ρ f v g x

theorem coefficient_evaluation (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E)
    (v : coefficientSpace ρ f) :
    coefficientMap ρ f v 1 = ⟪v, (⟨f, seed_mem_coefficientSpace ρ f⟩ : coefficientSpace ρ f)⟫_ℝ := by
  simp [coefficientMap]

theorem coefficient_bound (ρ : G →* E ≃ₗᵢ[ℝ] E) (f v : E) (x : G) :
    |coefficientMap ρ f v x| ≤ ‖v‖ * ‖f‖ := by
  simpa [coefficientMap] using abs_real_inner_le_norm v (ρ x f)

/-- The action is a representation, not just a collection of isometries. -/
noncomputable def coefficientRepresentation (ρ : G →* E ≃ₗᵢ[ℝ] E) (f : E) :
    G →* coefficientSpace ρ f ≃ₗᵢ[ℝ] coefficientSpace ρ f where
  toFun := coefficientAction ρ f
  map_one' := by ext v; simp [coefficientAction]
  map_mul' g h := by ext v; simp [coefficientAction, map_mul]

/-- The representation Laplacian applied to the seed. -/
noncomputable def seedLaplacian (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (f : E) : E :=
  f - (S.card : ℝ)⁻¹ • ∑ s ∈ S, ρ s f

/-- Right differences of coefficient functions are evaluations against translated
seed differences. This fixes the left/right convention used in the manuscript. -/
theorem coefficient_difference (ρ : G →* E ≃ₗᵢ[ℝ] E) (f v : E) (x s : G) :
    coefficientMap ρ f v (x * s) - coefficientMap ρ f v x =
      ⟪v, ρ x (ρ s f - f)⟫_ℝ := by
  simp [coefficientMap, map_mul, inner_sub_right]

theorem coefficient_laplacian (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (f v : E) (x : G) :
    coefficientMap ρ f v x - (S.card : ℝ)⁻¹ * ∑ s ∈ S, coefficientMap ρ f v (x * s) =
      ⟪v, ρ x (seedLaplacian ρ S f)⟫_ℝ := by
  simp [coefficientMap, seedLaplacian, map_mul, inner_sub_right, inner_sum, inner_smul_right]

/-- Pointwise almost harmonicity needs only the norm of the seed Laplacian. -/
theorem coefficient_laplacian_bound (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (f v : E) (x : G) :
    |coefficientMap ρ f v x - (S.card : ℝ)⁻¹ * ∑ s ∈ S, coefficientMap ρ f v (x * s)| ≤
      ‖v‖ * ‖seedLaplacian ρ S f‖ := by
  rw [coefficient_laplacian]
  simpa using abs_real_inner_le_norm v (ρ x (seedLaplacian ρ S f))

/-- The averaged Dirichlet identity. Symmetry of `S` is not needed for this real
quadratic identity (it is needed separately for self-adjointness of the Laplacian). -/
theorem seed_energy_identity (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (f : E) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s f - f‖ ^ 2 = 2 * ⟪seedLaplacian ρ S f, f⟫_ℝ := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hterm : ∀ s, ‖ρ s f - f‖ ^ 2 = 2 * ‖f‖ ^ 2 - 2 * ⟪ρ s f, f⟫_ℝ := by
    intro s
    rw [norm_sub_sq_real, (ρ s).norm_map]
    ring
  simp_rw [hterm]
  simp only [seedLaplacian, inner_sub_left, real_inner_smul_left, sum_inner,
    real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Normalized seed energy gives the manuscript's averaged Lipschitz bound. -/
theorem coefficient_gradient_bound (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (f v : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s f - f‖ ^ 2 = 1) (x : G) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ f v (x * s) - coefficientMap ρ f v x) ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsum : ∑ s ∈ S, (coefficientMap ρ f v (x * s) - coefficientMap ρ f v x) ^ 2 ≤
      ‖v‖ ^ 2 * ∑ s ∈ S, ‖ρ s f - f‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [coefficient_difference]
    simpa only [← sq, real_inner_self_eq_norm_sq, (ρ x).norm_map] using
      real_inner_mul_inner_self_le v (ρ x (ρ s f - f))
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  calc (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        (coefficientMap ρ f v (x * s) - coefficientMap ρ f v x) ^ 2
      ≤ (S.card : ℝ)⁻¹ * (‖v‖ ^ 2 * ∑ s ∈ S, ‖ρ s f - f‖ ^ 2) := h
    _ = ‖v‖ ^ 2 * ((S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s f - f‖ ^ 2) := by ring
    _ = ‖v‖ ^ 2 := by rw [henergy, mul_one]

end Vtlean.Finitary
