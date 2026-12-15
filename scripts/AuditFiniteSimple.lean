import Vtlean

open Vtlean.FiniteSimple

open scoped Pointwise
open Real
universe u

/-- The finite-simple-group theorem in the draft, with the diameter of the
actual undirected Cayley graph and with the padded word ball expanded. -/
def DraftSimple : Prop :=
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G →
        ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
          (∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) →
            b * (log R)^2 / (log (exp 1 + log R))^4 ≤
              log ((@Finset.card G (by
                classical
                exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ (Nat.floor R))) : ℝ)) ∧
          log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
            C * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2

example : DraftSimple.{u} := growth_and_diameter
example : DraftSimple.{0} := growth_and_diameter
example : DraftSimple.{1} := growth_and_diameter

/-- The direct set formulation has no finset powers or floors.
Use noncommuting elements to state nonabelianness independently. -/
example {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ∃ x y : G, x * y ≠ y * x) (S : Set G)
    (hs : Subgroup.closure S = ⊤) :
    (∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley S).diam : ℝ) →
      exp (-9000000) * (log R)^2 / (log (exp 1 + log R))^4 ≤
        log (({x : G | ∃ w : List G, (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ R ∧ w.prod = x}.ncard) : ℝ)) ∧
    log ((SimpleGraph.mulCayley S).diam : ℝ) ≤
      exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 := by
  obtain ⟨x,y,hxy⟩ := hna
  exact growth_and_diameter_words (fun h => hxy (isMulCommutative_iff.mp h x y)) S hs

/-- The upper endpoint uses the whole group and accepts equality. -/
example {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) (S : Finset G)
    (hs : Subgroup.closure (S : Set G) = ⊤) :
    let D : ℝ := (SimpleGraph.mulCayley (S : Set G)).diam
    exp (-9000000) * (log D)^2 / (log (exp 1 + log D))^4 ≤ log (Nat.card G : ℝ) := by
  have h := growth_explicit hna hs (Nat.one_le_cast.mpr (diam_pos hs)) le_rfl
  rwa [card_at_diam hs] at h

/-- The important small-radius endpoint, even at diameter one. -/
example {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) (S : Finset G)
    (hs : Subgroup.closure (S : Set G) = ⊤) :
    0 ≤ log ((Vtlean.NonVN.ball S 1).card : ℝ) := by
  simpa only [Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] using
    growth_explicit hna hs le_rfl (Nat.one_le_cast.mpr (diam_pos hs))

/-- The exponent of the ordinary n-fold power must use (log log n)^4. -/
example {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) (S : Finset G)
    (hs : Subgroup.closure (S : Set G) = ⊤) (n : ℕ)
    (hn : 3 ≤ n) (hd : n ≤ (SimpleGraph.mulCayley (S : Set G)).diam) :
    (n : ℝ) ^ (exp (-9000000) * log n / (log (log n))^4) ≤
      ((@Finset.card G (by
        classical
        exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ n)) : ℝ) :=
  growth_nat hna hs n hn hd

#check Vtlean.FiniteSimple.growth_and_diameter
#check Vtlean.FiniteSimple.growth
#check Vtlean.FiniteSimple.growth_explicit
#check Vtlean.FiniteSimple.growth_rpow
#check Vtlean.FiniteSimple.diameter
#check Vtlean.FiniteSimple.diameter_explicit
#check Vtlean.FiniteSimple.diameter_exp
#check Vtlean.FiniteSimple.growth_loglog
#check Vtlean.FiniteSimple.growth_nat
#check Vtlean.FiniteSimple.growth_and_diameter_words
#check Vtlean.FiniteSimple.diameter_subpolynomial_at
#check Vtlean.FiniteSimple.diameter_subpolynomial

#print axioms Vtlean.FiniteSimple.growth_and_diameter
#print axioms Vtlean.FiniteSimple.growth
#print axioms Vtlean.FiniteSimple.growth_explicit
#print axioms Vtlean.FiniteSimple.growth_rpow
#print axioms Vtlean.FiniteSimple.diameter
#print axioms Vtlean.FiniteSimple.diameter_explicit
#print axioms Vtlean.FiniteSimple.diameter_exp
#print axioms Vtlean.FiniteSimple.growth_loglog
#print axioms Vtlean.FiniteSimple.growth_nat
#print axioms Vtlean.FiniteSimple.growth_and_diameter_words
#print axioms Vtlean.FiniteSimple.diameter_subpolynomial_at
#print axioms Vtlean.FiniteSimple.diameter_subpolynomial
#print axioms Vtlean.FiniteSimple.cayley_symmMark
#print axioms Vtlean.FiniteSimple.marking
#print axioms Vtlean.FiniteSimple.connected
#print axioms Vtlean.FiniteSimple.dist_iff
#print axioms Vtlean.FiniteSimple.diam_le_iff
#print axioms Vtlean.FiniteSimple.diam_pos
#print axioms Vtlean.FiniteSimple.diam_lt_order
#print axioms Vtlean.FiniteSimple.card_at_diam
#print axioms Vtlean.FiniteSimple.cyclic_commutative
#print axioms Vtlean.FiniteSimple.covered_full
#print axioms Vtlean.FiniteSimple.series_covers
#print axioms Vtlean.FiniteSimple.hasSeries_iff_full
#print axioms Vtlean.FiniteSimple.diam_le_short_of_small_ball
#print axioms Vtlean.FiniteSimple.growth_of_short
#print axioms Vtlean.FiniteSimple.growth_at
#print axioms Vtlean.FiniteSimple.diameter_squared
#print axioms Vtlean.FiniteSimple.ell_sq_le
#print axioms Vtlean.FiniteSimple.ell_bound
#print axioms Vtlean.NonVN.uniform_series
#print axioms Vtlean.NonVN.loglog_of_growthTerm
#print axioms Vtlean.NonVN.log_power_estimate

/-- A generator-independent variant, with the maximum expanded and
a generating set certified to attain it. -/
example {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) :
    let D := sSup ((fun S : Set G => (SimpleGraph.mulCayley S).diam) ''
      {S : Set G | Subgroup.closure S = ⊤})
    (∃ T : Set G, Subgroup.closure T = ⊤ ∧ (SimpleGraph.mulCayley T).diam = D) ∧
      (∀ A : Set G, Subgroup.closure A = ⊤ → (SimpleGraph.mulCayley A).diam ≤ D) ∧
      log (D : ℝ) ≤
        exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 :=
  ⟨exists_maxDiameter G, fun _ hs => diam_le_maxDiameter hs, diameter_max hna⟩

#check Vtlean.FiniteSimple.maxDiameter_spec
#check Vtlean.FiniteSimple.diameter_max
#check Vtlean.FiniteSimple.diameter_max_exp
#check Vtlean.FiniteSimple.diameter_max_subpolynomial
#print axioms Vtlean.FiniteSimple.maxDiameter_spec
#print axioms Vtlean.FiniteSimple.diam_le_maxDiameter
#print axioms Vtlean.FiniteSimple.exists_maxDiameter
#print axioms Vtlean.FiniteSimple.exists_maxDiameter_finset
#print axioms Vtlean.FiniteSimple.diameter_max
#print axioms Vtlean.FiniteSimple.diameter_max_exp
#print axioms Vtlean.FiniteSimple.diameter_max_subpolynomial
