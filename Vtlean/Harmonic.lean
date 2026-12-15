import Vtlean.WeightedGraph
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lipschitz harmonic functions

This file formalizes Eberhard–Manners, Section 1: the local Dirichlet energy `E^v(f)`, the
Lipschitz (semi)norm `‖f‖_Lip`, the harmonic condition, and the space `H_L(Γ)` of Lipschitz
harmonic functions on a `Vtlean.VTGraph`.

## Main definitions

* `Vtlean.VTGraph.localEnergy`: the local Dirichlet energy `E^v(f) = ∑_{w ∼ v} ν(v,w) |f(w) - f(v)|²`.
* `Vtlean.VTGraph.IsHarmonic`: the mean-value property `f(v) = ∑_{w ∼ v} ν(v,w) f(w)`.
* `Vtlean.VTGraph.IsLipschitz`: boundedness of the local Dirichlet energy.
* `Vtlean.VTGraph.HL`: the submodule of Lipschitz harmonic functions.
-/

namespace Vtlean.VTGraph

variable {V : Type*} (Γ : Vtlean.VTGraph V)

/-- The local (squared) Dirichlet energy of `f` at `v`,
`E^v(f) = ∑_{w ∼ v} ν(v,w) |f(w) - f(v)|²`. -/
noncomputable def localEnergy (f : V → ℂ) (v : V) : ℝ :=
  ∑ᶠ w, Γ.ν v w * ‖f w - f v‖ ^ 2

/-- `f` is Lipschitz if its local Dirichlet energy is bounded over all vertices; equivalently,
the Lipschitz (semi)norm `‖f‖_Lip² := sup_v E^v(f)` is finite. -/
def IsLipschitz (f : V → ℂ) : Prop :=
  BddAbove (Set.range fun v => Γ.localEnergy f v)

/-- The Lipschitz (semi)norm, `‖f‖_Lip² = sup_{v} E^v(f)`. -/
noncomputable def lipschitzNormSq (f : V → ℂ) : ℝ :=
  sSup (Set.range fun v => Γ.localEnergy f v)

/-- `f` is harmonic if it satisfies the mean-value property `f(v) = ∑_{w ∼ v} ν(v,w) f(w)`. -/
def IsHarmonic (f : V → ℂ) : Prop :=
  ∀ v, f v = ∑ᶠ w, (Γ.ν v w : ℂ) * f w

/-- `ν(v, ·) : V → ℂ` (the edge weight cast to `ℂ`) has finite support. -/
lemma hasFiniteSupport_ν_complex (v : V) :
    (Function.support (fun w => (Γ.ν v w : ℂ))).Finite := by
  have heq : Function.support (fun w => (Γ.ν v w : ℂ)) = Function.support (Γ.ν v) := by
    ext w; simp [Function.mem_support]
  rw [heq]
  exact Γ.hasFiniteSupport_ν v

/-- For any `h : V → ℂ`, the function `w ↦ ν(v, w) h(w)` has finite support. -/
lemma hasFiniteSupport_ν_mul (v : V) (h : V → ℂ) :
    (Function.support (fun w => (Γ.ν v w : ℂ) * h w)).Finite := by
  apply (Γ.hasFiniteSupport_ν_complex v).subset
  intro w hw
  simp only [Function.mem_support] at hw ⊢
  intro hν
  exact hw (by rw [hν]; ring)

/-- Any `finsum` of the form `∑ᶠ w, ν(v,w) * h(w)` (complex-valued) equals the `Finset.sum`
over the (finite) neighbour set of `v`. -/
lemma finsum_ν_complex_mul_eq_sum (v : V) (h : V → ℂ) :
    (∑ᶠ w, (Γ.ν v w : ℂ) * h w) = ∑ w ∈ Γ.neighborFinset v, (Γ.ν v w : ℂ) * h w := by
  apply finsum_eq_finsetSum_of_support_subset
  intro w hw
  simp only [Function.mem_support] at hw
  simp only [Finset.mem_coe, Γ.mem_neighborFinset]
  by_contra hadj
  exact hw (by rw [Γ.ν_eq_zero_of_not_adj hadj]; simp)

/-- Casting the row-stochasticity condition `∑_{w ∼ v} ν(v,w) = 1` to `ℂ`. -/
lemma finsum_ν_complex (v : V) : (∑ᶠ w, (Γ.ν v w : ℂ)) = 1 := by
  have heq : (∑ᶠ w, (Γ.ν v w : ℂ)) = ∑ w ∈ Γ.neighborFinset v, (Γ.ν v w : ℂ) := by
    apply finsum_eq_finsetSum_of_support_subset
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Finset.mem_coe, Γ.mem_neighborFinset]
    by_contra hadj
    exact hw (by rw [Γ.ν_eq_zero_of_not_adj hadj]; simp)
  rw [heq]
  norm_cast
  exact Γ.ν_sum_one_finset v

/-- The local Dirichlet energy at any vertex is bounded by the Lipschitz norm. -/
lemma localEnergy_le_lipschitzNormSq {f : V → ℂ} (hf : Γ.IsLipschitz f) (v : V) :
    Γ.localEnergy f v ≤ Γ.lipschitzNormSq f :=
  le_csSup hf ⟨v, rfl⟩

lemma isHarmonic_zero : Γ.IsHarmonic (fun _ => 0) := by
  intro v; simp

lemma isHarmonic_const (c : ℂ) : Γ.IsHarmonic (fun _ => c) := by
  intro v
  have h1 : (∑ᶠ w, (Γ.ν v w : ℂ) * c) = (∑ᶠ w, (Γ.ν v w : ℂ)) * c :=
    (finsum_mul' (fun w => (Γ.ν v w : ℂ)) c (Γ.hasFiniteSupport_ν_complex v)).symm
  rw [h1, Γ.finsum_ν_complex v, one_mul]

lemma isHarmonic_add {f g : V → ℂ} (hf : Γ.IsHarmonic f) (hg : Γ.IsHarmonic g) :
    Γ.IsHarmonic (f + g) := by
  intro v
  show f v + g v = ∑ᶠ w, (Γ.ν v w : ℂ) * (f w + g w)
  have hsplit : (∑ᶠ w, (Γ.ν v w : ℂ) * (f w + g w))
      = (∑ᶠ w, (Γ.ν v w : ℂ) * f w) + ∑ᶠ w, (Γ.ν v w : ℂ) * g w := by
    rw [← finsum_add_distrib (Γ.hasFiniteSupport_ν_mul v f) (Γ.hasFiniteSupport_ν_mul v g)]
    congr 1; ext w; ring
  rw [hsplit, ← hf v, ← hg v]

lemma isHarmonic_smul (c : ℂ) {f : V → ℂ} (hf : Γ.IsHarmonic f) :
    Γ.IsHarmonic (c • f) := by
  intro v
  show c * f v = ∑ᶠ w, (Γ.ν v w : ℂ) * (c * f w)
  have hpull : (∑ᶠ w, (Γ.ν v w : ℂ) * (c * f w)) = c * ∑ᶠ w, (Γ.ν v w : ℂ) * f w := by
    rw [mul_finsum' (fun w => (Γ.ν v w : ℂ) * f w) c (Γ.hasFiniteSupport_ν_mul v f)]
    congr 1; ext w; ring
  rw [hpull, ← hf v]

lemma isHarmonic_neg {f : V → ℂ} (hf : Γ.IsHarmonic f) : Γ.IsHarmonic (-f) := by
  have h := Γ.isHarmonic_smul (-1) hf
  rwa [neg_one_smul] at h

lemma isHarmonic_sub {f g : V → ℂ} (hf : Γ.IsHarmonic f) (hg : Γ.IsHarmonic g) :
    Γ.IsHarmonic (f - g) := by
  rw [sub_eq_add_neg]
  exact Γ.isHarmonic_add hf (Γ.isHarmonic_neg hg)

lemma isLipschitz_zero : Γ.IsLipschitz (fun _ => 0) := by
  refine ⟨0, ?_⟩
  rintro x ⟨v, rfl⟩
  simp [localEnergy]

lemma isLipschitz_const (c : ℂ) : Γ.IsLipschitz (fun _ => c) := by
  refine ⟨0, ?_⟩
  rintro x ⟨v, rfl⟩
  simp [localEnergy]

/-- Pointwise bound underlying the parallelogram-type inequality
`‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : (0:ℝ) ≤ ‖a + b‖ := norm_nonneg _
  have h3 : (0:ℝ) ≤ ‖a‖ := norm_nonneg _
  have h4 : (0:ℝ) ≤ ‖b‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_self_le_mul_self h2 h1]

lemma localEnergy_add_le (f g : V → ℂ) (v : V) :
    Γ.localEnergy (f + g) v ≤ 2 * Γ.localEnergy f v + 2 * Γ.localEnergy g v := by
  have e1 : Γ.localEnergy (f + g) v
      = ∑ w ∈ Γ.neighborFinset v, Γ.ν v w * ‖(f + g) w - (f + g) v‖ ^ 2 :=
    Γ.finsum_ν_mul_real_eq_sum v _
  have e2 : Γ.localEnergy f v = ∑ w ∈ Γ.neighborFinset v, Γ.ν v w * ‖f w - f v‖ ^ 2 :=
    Γ.finsum_ν_mul_real_eq_sum v _
  have e3 : Γ.localEnergy g v = ∑ w ∈ Γ.neighborFinset v, Γ.ν v w * ‖g w - g v‖ ^ 2 :=
    Γ.finsum_ν_mul_real_eq_sum v _
  rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have heq : (f + g) w - (f + g) v = (f w - f v) + (g w - g v) := by
    show (f w + g w) - (f v + g v) = (f w - f v) + (g w - g v)
    ring
  rw [heq]
  calc Γ.ν v w * ‖(f w - f v) + (g w - g v)‖ ^ 2
      ≤ Γ.ν v w * (2 * ‖f w - f v‖ ^ 2 + 2 * ‖g w - g v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_add_sq_le _ _) (Γ.ν_nonneg v w)
    _ = 2 * (Γ.ν v w * ‖f w - f v‖ ^ 2) + 2 * (Γ.ν v w * ‖g w - g v‖ ^ 2) := by ring

lemma isLipschitz_add {f g : V → ℂ} (hf : Γ.IsLipschitz f) (hg : Γ.IsLipschitz g) :
    Γ.IsLipschitz (f + g) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨2 * Bf + 2 * Bg, ?_⟩
  rintro x ⟨v, rfl⟩
  refine (Γ.localEnergy_add_le f g v).trans ?_
  have hf' : Γ.localEnergy f v ≤ Bf := hBf ⟨v, rfl⟩
  have hg' : Γ.localEnergy g v ≤ Bg := hBg ⟨v, rfl⟩
  linarith

lemma localEnergy_smul (c : ℂ) (f : V → ℂ) (v : V) :
    Γ.localEnergy (c • f) v = ‖c‖ ^ 2 * Γ.localEnergy f v := by
  show (∑ᶠ w, Γ.ν v w * ‖c * f w - c * f v‖ ^ 2) = ‖c‖ ^ 2 * ∑ᶠ w, Γ.ν v w * ‖f w - f v‖ ^ 2
  rw [mul_finsum' (fun w => Γ.ν v w * ‖f w - f v‖ ^ 2) (‖c‖ ^ 2)
      (Γ.hasFiniteSupport_ν_mul_real v _)]
  apply finsum_congr
  intro w
  have : c * f w - c * f v = c * (f w - f v) := by ring
  rw [this, norm_mul, mul_pow]
  ring

lemma isLipschitz_smul (c : ℂ) {f : V → ℂ} (hf : Γ.IsLipschitz f) :
    Γ.IsLipschitz (c • f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨‖c‖ ^ 2 * B, ?_⟩
  rintro x ⟨v, rfl⟩
  show Γ.localEnergy (c • f) v ≤ ‖c‖ ^ 2 * B
  rw [Γ.localEnergy_smul]
  exact mul_le_mul_of_nonneg_left (hB ⟨v, rfl⟩) (sq_nonneg _)

lemma isLipschitz_neg {f : V → ℂ} (hf : Γ.IsLipschitz f) : Γ.IsLipschitz (-f) := by
  have h := Γ.isLipschitz_smul (-1) hf
  rwa [neg_one_smul] at h

lemma isLipschitz_sub {f g : V → ℂ} (hf : Γ.IsLipschitz f) (hg : Γ.IsLipschitz g) :
    Γ.IsLipschitz (f - g) := by
  rw [sub_eq_add_neg]
  exact Γ.isLipschitz_add hf (Γ.isLipschitz_neg hg)

/-- The space `H_L(Γ)` of Lipschitz harmonic functions on `Γ`, as a `ℂ`-submodule of `V → ℂ`. -/
noncomputable def HL : Submodule ℂ (V → ℂ) where
  carrier := {f | Γ.IsHarmonic f ∧ Γ.IsLipschitz f}
  zero_mem' := ⟨Γ.isHarmonic_zero, Γ.isLipschitz_zero⟩
  add_mem' hf hg := ⟨Γ.isHarmonic_add hf.1 hg.1, Γ.isLipschitz_add hf.2 hg.2⟩
  smul_mem' c _f hf := ⟨Γ.isHarmonic_smul c hf.1, Γ.isLipschitz_smul c hf.2⟩

end Vtlean.VTGraph
