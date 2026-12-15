import Vtlean.FiniteSimple.Diameter
import Vtlean.NonVN.WordForms

/-!
# Natural radii, the ordinary log-log bound and word descriptions

Keep the exact Cayley graph of the original marking in all conclusions.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable [Finite G] [IsSimpleGroup G] {S : Finset G} {R : ℝ}

/-- The power bound without smoothing, including the final radius. -/
theorem growth_loglog (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 3 ≤ R) (hd : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    R ^ (exp (-9000000) * log R / (log (log R))^4) ≤ ((ball S R).card : ℝ) :=
  loglog_of_growthTerm hr (growth_at hna hs (by linarith) hd)

/-- The cardinality of the padded n-fold product with the ordinary
log-log denominator, for every integer 3 ≤ n ≤ diam(G,S). -/
theorem growth_nat (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤) (n : ℕ)
    (hn : 3 ≤ n) (hd : n ≤ (SimpleGraph.mulCayley (S : Set G)).diam) :
    (n:ℝ) ^ (exp (-9000000) * log n / (log (log n))^4) ≤
      ((@Finset.card G (by
        classical
        exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ n)) : ℝ) := by
  rw [← ball_nat]
  exact growth_loglog hna hs (by exact_mod_cast hn) (Nat.cast_le.mpr hd)

/-- A subset of a finite group is automatically finite. This version uses
the set of products of lists of length at most R, without any padding. -/
theorem growth_and_diameter_words (hna : ¬ IsMulCommutative G)
    (A : Set G) (ha : Subgroup.closure A = ⊤) :
    (∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley A).diam : ℝ) →
      exp (-9000000) * (log R)^2 / (log (exp 1 + log R))^4 ≤
        log ((wordSet A R).ncard : ℝ)) ∧
    log ((SimpleGraph.mulCayley A).diam : ℝ) ≤
      exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 := by
  have hf : A.Finite := Set.toFinite A
  have hs : Subgroup.closure (hf.toFinset : Set G) = ⊤ := by rwa [hf.coe_toFinset]
  constructor
  · intro R hr hd
    rw [wordSet_eq A hf (zero_le_one.trans hr), Set.ncard_coe_finset]
    exact growth_explicit hna hs hr (by rwa [hf.coe_toFinset])
  · simpa only [hf.coe_toFinset] using diameter_explicit hna hs

end Vtlean.FiniteSimple
