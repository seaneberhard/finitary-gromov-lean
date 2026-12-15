import Vtlean.Finitary.SingleScaleVirtuallyPolycyclic
import Vtlean.Finitary.SimpleMultiscaleDiameter

/-! # Growth endpoints with the manuscript's inverse-adjoined word metric -/

namespace Vtlean.Finitary

universe u

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Adjoining inverses gives symmetric whole-group generators with no change
to the manuscript's word metric, which is defined using exactly this union. -/
theorem symmetrized_generators [DecidableEq G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (∀ s ∈ S ∪ S⁻¹, s⁻¹ ∈ S ∪ S⁻¹) ∧
      Subgroup.closure ((S ∪ S⁻¹ : Finset G) : Set G) = ⊤ := by
  constructor
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv hs)
    · exact Finset.mem_union_left _ (by simpa using Finset.inv_mem_inv hs)
  · apply top_unique
    rw [← hgen]
    exact Subgroup.closure_mono (fun s hs => Finset.mem_union_left _ hs)

/-- The literal finite ball in the manuscript metric of an arbitrary set `S`:
words of length at most `floor R` in `S ∪ S⁻¹`, padded by the identity.
Equality decisions are chosen classically inside the definition. -/
noncomputable def manuscriptWordBall (S : Finset G) (R : ℝ) : Finset G := by
  classical
  exact wordBall (S ∪ S⁻¹) ⌊R⌋₊

/-- The classical equality decisions do not change the underlying finite ball. -/
theorem manuscriptWordBall_eq_wordBall [DecidableEq G] (S : Finset G) (R : ℝ) :
    manuscriptWordBall S R = wordBall (S ∪ S⁻¹) ⌊R⌋₊ := by
  have hdec : (inferInstance : DecidableEq G) = Classical.decEq G := Subsingleton.elim _ _
  cases hdec
  rfl

/-- The actual least exhausting radius in the same inverse-adjoined metric.
Equality decisions are chosen classically inside the definition. -/
noncomputable def manuscriptWordDiameter [Finite G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : ℕ := by
  classical
  exact wordDiameter (S ∪ S⁻¹) (symmetrized_generators S hgen).1
    (symmetrized_generators S hgen).2

/-- The classical equality decisions do not change the least exhausting radius. -/
theorem manuscriptWordDiameter_eq_wordDiameter [DecidableEq G] [Finite G]
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    manuscriptWordDiameter S hgen =
      wordDiameter (S ∪ S⁻¹) (symmetrized_generators S hgen).1
        (symmetrized_generators S hgen).2 := by
  have hdec : (inferInstance : DecidableEq G) = Classical.decEq G := Subsingleton.elim _ _
  cases hdec
  rfl

/-- For symmetric sets this is literally the existing word ball. -/
theorem manuscriptWordBall_eq_of_symmetric [DecidableEq G] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (R : ℝ) : manuscriptWordBall S R = wordBall S ⌊R⌋₊ := by
  have hinv : S⁻¹ ⊆ S := by
    intro s hs
    have hi : s⁻¹ ∈ S := by simpa using Finset.inv_mem_inv hs
    simpa only [inv_inv] using hsym _ hi
  rw [manuscriptWordBall_eq_wordBall, Finset.union_eq_left.mpr hinv]

/-- Uniform non-VP growth for arbitrary finite generating sets, in the exact
inverse-adjoined ball convention of the manuscript. -/
theorem manuscript_nonVP_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      (¬ IsVirtuallyPolycyclic G) → ∀ R : ℝ, 1 ≤ R →
        Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨b, hb, hgrowth⟩ := nonVP_growth_two_sub.{u} hη hηmax
  refine ⟨b, hb, ?_⟩
  intro G _ S hgen hG R hR
  obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
  simpa only [manuscriptWordBall_eq_wordBall] using
    hgrowth (S ∪ S⁻¹) hsym hgen' hG R hR

/-- Single-exponential single-scale VP criterion without a symmetry premise on
the original generating set; its metric adjoins inverses as in the manuscript. -/
theorem manuscript_single_scale_virtuallyPolycyclic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      ∀ R d : ℝ, 1 ≤ d → Real.exp (C * d ^ (1 + ε)) ≤ R →
        ((manuscriptWordBall S R).card : ℝ) ≤ R ^ d → IsVirtuallyPolycyclic G := by
  classical
  obtain ⟨C, hC, hVP⟩ := single_scale_virtuallyPolycyclic.{u} hε
  refine ⟨C, hC, ?_⟩
  intro G _ S hgen R d hd hscale hvol
  obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
  apply hVP (S ∪ S⁻¹) hsym hgen' R d hd hscale
  simpa only [manuscriptWordBall_eq_wordBall] using hvol

/-- Uniform finite-simple logarithmic growth for arbitrary finite generating
sets, at all real radii from one through the same metric's actual diameter. -/
theorem manuscript_finite_simple_log_growth_two_sub {η : ℝ}
    (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) → ∀ R : ℝ,
      1 ≤ R → R ≤ manuscriptWordDiameter S hgen →
        b * (Real.log R) ^ (2 - η) ≤ Real.log ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨b, hb, hgrowth⟩ := finite_simple_log_growth_two_sub.{u} hη hηmax
  refine ⟨b, hb, ?_⟩
  intro G _ _ _ S hgen hnonab R hR hdiam
  rw [manuscriptWordDiameter_eq_wordDiameter] at hdiam
  simpa only [manuscriptWordBall_eq_wordBall] using
    hgrowth (S ∪ S⁻¹) (symmetrized_generators S hgen).1
      (symmetrized_generators S hgen).2 hnonab R hR hdiam

/-- Uniform half-plus-epsilon diameter bound in the manuscript metric. -/
theorem manuscript_finite_simple_diameter_half_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) →
      (manuscriptWordDiameter S hgen : ℝ) ≤
        Real.exp (C * (Real.log (Nat.card G : ℝ)) ^ (0.5 + ε)) := by
  classical
  obtain ⟨C, hC, hdiam⟩ := finite_simple_diameter_half_add.{u} hε
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ S hgen hnonab
  simpa only [manuscriptWordDiameter_eq_wordDiameter] using
    hdiam (S ∪ S⁻¹) (symmetrized_generators S hgen).1
      (symmetrized_generators S hgen).2 hnonab

end Vtlean.Finitary
