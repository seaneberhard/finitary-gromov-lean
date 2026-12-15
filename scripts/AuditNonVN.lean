import Vtlean

open Vtlean.NonVN
open scoped Pointwise

universe u
/-- Independent test of the type and every quantifier, with the word ball,
nilpotence and finite-index predicates expanded. -/
example :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ (∃ H : Subgroup G, Group.IsNilpotent H ∧ H.FiniteIndex) →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((@Finset.card G (by
              classical
              exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ (Nat.floor R))) : ℝ) :=
  nonVN_growth

/-- Independent audit of the unconditional short series. -/
example :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
        Subgroup.closure (S : Set G) = ⊤ → 1 < R →
        Real.log ((ball S R).card : ℝ) <
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 →
        ∃ q, Series (ball S (R ^ ((1:ℝ)/10))) ⊥ ⊤ q := short_series

/-- Independent check of the natural-radius form through the package entry point. -/
example {G : Type u} [Group G] (S : Finset G)
    (gen : Subgroup.closure (S : Set G) = ⊤)
    (h : ¬ (∃ H : Subgroup G, Group.IsNilpotent H ∧ H.FiniteIndex))
    (n : ℕ) (hn : 3 ≤ n) :
    (n:ℝ) ^ (Real.exp (-9000000) * Real.log n / (Real.log (Real.log n))^4) ≤
      ((@Finset.card G (by
        classical
        exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ n)) : ℝ) :=
  nonVN_growth_nat S gen h n hn

example : Target.{0} := nonVN_growth
example : Target.{1} := nonVN_growth

/-- No finset powers, identity padding or flooring appear in this test. -/
example :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Set G),
        S.Finite → Subgroup.closure S = ⊤ →
        ¬ (∃ H : Subgroup G, Group.IsNilpotent H ∧ H.FiniteIndex) →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log (({x : G | ∃ w : List G, (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧
              (w.length : ℝ) ≤ R ∧ w.prod = x}.ncard) : ℝ) :=
  nonVN_growth_words

/-- This checks the fixed-loss shape, with the non-VN premise. -/
example {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((ball S R).card : ℝ) :=
  ⟨Real.exp (-9000000) * (η/4)^4, by positivity, nonVN_growth_two_sub hη hηmax.le⟩

-- Exact public results and their axiom dependencies.
#check nonVN_growth
#check nonVN_growth_exp
#check nonVN_growth_rpow
#check growth_explicit
#check nonVN_growth_loglog
#check nonVN_growth_nat
#check nonVN_growth_words
#check nonVN_growth_two_sub
#print growthConstant
#print axioms nonVN_growth
#print axioms nonVN_growth_exp
#print axioms nonVN_growth_rpow
#print axioms growth_explicit
#print axioms nonVN_growth_loglog
#print axioms nonVN_growth_nat
#print axioms nonVN_growth_words
#print axioms nonVN_growth_two_sub

-- Intermediate estimates and geometry of the short series.
#check short_series_explicit
#check Extension.cyclic_extension
#check Series.ascend_uniform
#print Step
#print CyclicBy
#print Covered
#print EvaluationPacking
#print WordReduction
#print BandSelection
#print Compression.Band
#print axioms target_literal
#print axioms mem_ball_iff
#print axioms growth_iff_exp
#print axioms growth_iff_rpow
#print axioms shrink_generators
#print axioms milnor
#print axioms quadratic_contraction
#print axioms layer_generates
#print axioms layer_displacement
#print axioms Compression.collision
#print axioms Compression.comm_bound
#print axioms Compression.orbit_motion
#print axioms pack_products
#print axioms reduction_of_motion
#print axioms derived_refinement
#print axioms quotient_lift
#print axioms calibrate
#print axioms Calibration.quotient_bound
#print axioms Setup.iteration
#print axioms Iteration.advance
#print axioms descend
#print axioms full_induction
#print axioms short_series_of_reduction
#print axioms Series.few_infinite
#print axioms Series.ascend
#print axioms image_net
#print axioms Compression.small_cover
#print axioms Window.layer_cost
#print axioms Room.step_motion
#print axioms last_motion
#print axioms one_step
#print axioms word_reduction_of_packing
#print axioms Info.mean_shift
#print axioms Info.Mixture.mean_shift
#print axioms good_time
#print axioms Marking.distance_iff
#print axioms Marking.graph_volume
#print axioms Marking.cayley_good_time
#print axioms Marking.carne
#print axioms Marking.tail
#print axioms Info.entropy_label
#print axioms Info.Mixture.rounded_shift
#print axioms Info.Process.endpoint_packing
#print axioms Marking.process
#print axioms Marking.first_letter_time
#print axioms Marking.walk_packing
#print axioms many_values
#print axioms Rotation.jump_error
#print axioms Rotation.state_cov
#print axioms Rotation.test_time
#print axioms Compression.retain_avg
#print axioms Compression.credit
#print axioms Compression.values_of_band
#print axioms packing_of_band
#print axioms FiniteEnergy.diagonal
#print axioms Rotation.finite_geometric
#print axioms Rotation.cov_geometric
#print axioms Rotation.test_lower
#print axioms Rotation.stable_time
#print axioms spectral_gap
#print axioms Block.loss_sq
#print axioms Block.trace_gap
#print axioms Block.capture_leak
#print axioms band_of_small_drift
#print axioms Rotation.iter_lim
#print axioms Rotation.small_drift
#print axioms Regular.action
#print axioms Regular.small_vector
#print axioms small_drift
#print axioms band_selection
#print axioms evaluation_packing
#print axioms word_reduction
#print axioms short_series
#print axioms short_series_explicit
#print axioms Extension.calibrated_cover
#print axioms Extension.slow
#print axioms Extension.Slow.orbit
#print axioms Extension.restrict_series
#print axioms Extension.maximal
#print axioms Extension.finite_lift
#print axioms Extension.invariant_core
#print axioms Extension.congruence_count
#print axioms Extension.collision
#print axioms Extension.length_bound
#print axioms Extension.Slow.quotient_orbit
#print axioms Extension.Gauge.period
#print axioms Extension.gauge_or_period
#print axioms Extension.periodic_quotient
#print axioms Extension.commute_iterate
#print axioms Extension.hall_relative
#print axioms Extension.Stages.periods
#print axioms Extension.Stages.enlarge
#print axioms Extension.all_stages
#print axioms Extension.nilpotent_lift
#print axioms Extension.cyclic_extension
#print axioms Series.ascend_uniform
#print axioms calibration_at_scale
#print axioms growthConstant_pos
#print axioms uniform_series
#print axioms virtually_nilpotent_of_small_ball
#print axioms growth_at
#print axioms target
#print axioms growthConstant_lower
#print axioms ell_le_loglog
#print axioms ball_nat
#print axioms wordSet_eq
#print axioms wordSet_finite
#print axioms ball_eq_of_mem

-- Alternative implications retained for comparison. The trace checks
-- that the final result uses the proved single-radius estimate.
#print CyclicExtension
#check nonVN_growth_of_reduction_and_cyclic
#check nonVN_growth_of_packing_and_cyclic
#check nonVN_growth_of_band_and_cyclic
#check nonVN_growth_of_cyclic
#print axioms nonVN_growth_of_reduction_and_cyclic
#print axioms nonVN_growth_of_packing_and_cyclic
#print axioms nonVN_growth_of_band_and_cyclic
#print axioms nonVN_growth_of_cyclic
