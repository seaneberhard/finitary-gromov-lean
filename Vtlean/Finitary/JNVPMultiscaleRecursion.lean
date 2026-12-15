import Vtlean.Finitary.MultiscaleRecursionState
import Vtlean.Finitary.MultiscaleRunningStep

/-! # Actual changing-group recursion in the non-VP multiscale branch -/

namespace Vtlean.Finitary

universe u

open scoped BigOperators

/-- A running group is an actual type with its group structure and generators.
The common scalar state records the cumulative resources across quotient steps. -/
structure JNVPMultiscaleState (R d θ K B : ℝ) (n t : ℕ) where
  Carrier : Type u
  [group : Group Carrier]
  [decEq : DecidableEq Carrier]
  data : MultiscaleRecursionState n θ K B t
  generators : Finset Carrier
  justNonVP : IsJustNonVirtuallyPolycyclic Carrier
  symmetric : ∀ s ∈ generators, s⁻¹ ∈ generators
  generates : Subgroup.closure (generators : Set Carrier) = ⊤
  growth : MultiscaleGrowthBounds generators (R ^ data.u) (d / data.u) data.degrees n

/-- Initial ball bounds in an actual JNVP group supply the initial state. -/
noncomputable def JNVPMultiscaleState.initial {G : Type u} [Group G] [DecidableEq G]
    (S : Finset G) (hG : IsJustNonVirtuallyPolycyclic G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (θ K : ℝ) (n : ℕ) :
    JNVPMultiscaleState.{u} R d θ K (multiscaleInitialPotentialFactor n * d) n 0 where
  Carrier := G
  data := MultiscaleRecursionState.initial d θ K n
  generators := S
  justNonVP := hG
  symmetric := hsym
  generates := hgen
  growth := by
    simpa only [MultiscaleRecursionState.initial, Real.rpow_one, div_one] using
      multiscale_initial_growth_bounds S hR hvol n

/-- The original non-VP group supplies an actual JNVP quotient and its image
generators; no initial group or growth bound is assumed as a replacement. -/
theorem exists_initial_JNVP_multiscale_state {G : Type u} [Group G] [DecidableEq G]
    (S : Finset G) (hG : ¬ IsVirtuallyPolycyclic G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (θ K : ℝ) (n : ℕ) :
    Nonempty (JNVPMultiscaleState.{u} R d θ K
      (multiscaleInitialPotentialFactor n * d) n 0) := by
  classical
  let : Group.FG G := Group.fg_iff.mpr ⟨(S : Set G), hgen, S.finite_toSet⟩
  obtain ⟨M, hM, f, hf, hJNVP⟩ := exists_justNonVirtuallyPolycyclic_surjection hG
  let := hM
  obtain ⟨hsymQ, hgenQ, hQ⟩ := multiscale_growth_bounds_surjective_image f hf S hsym hgen
    (multiscale_initial_growth_bounds S hR hvol n)
  exact ⟨JNVPMultiscaleState.initial (S.image f) hJNVP hsymQ hgenQ hR hQ.1 θ K n⟩

/-- Actual positive-radius ball bounds give terminal nonnegative potential
in every changing group, and hence the same uniform finite stage bound. -/
theorem JNVPMultiscaleState.control {R d θ K B : ℝ} {n t : ℕ}
    (x : JNVPMultiscaleState.{u} R d θ K B n t) (hR : 1 < R)
    (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ) (hθmax : θ ≤ 0.00000001) :
    x.data.budget ≤ 0.01 ∧ 0.99 ≤ x.data.u ∧ (t : ℝ) ≤ 4864 * K * B := by
  let : Group x.Carrier := x.group
  let : DecidableEq x.Carrier := x.decEq
  have hnonneg := (multiscale_growth_degrees_nonneg x.generators
    (Real.one_lt_rpow hR x.data.u_pos) x.growth).2
  have hP : 0 ≤ ∑ j : Fin n, x.data.degrees j :=
    Finset.sum_nonneg fun j _ => hnonneg j j.isLt
  have h := x.data.control hK hB hθ hθmax hP
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- An actual next JNVP quotient and its checked bounds advance the state
using the literal scalar updates. Both group types remain in the same universe. -/
noncomputable def JNVPMultiscaleState.advance {R d θ K B : ℝ} {n t : ℕ}
    (x : JNVPMultiscaleState.{u} R d θ K B n t) (i : Fin n) (D : ℝ)
    (hR : 1 < R) (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hθmax : θ ≤ 0.00000001) (hD : 1 ≤ D)
    (hκ : 0 ≤ multiscaleBudget θ K B D) (hκmax : multiscaleBudget θ K B D < 1)
    {H : Type u} [Group H] [DecidableEq H] (T : Finset H)
    (hH : IsJustNonVirtuallyPolycyclic H) (hsym : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure (T : Set H) = ⊤)
    (hnew : MultiscaleGrowthBounds T
      ((R ^ x.data.u) ^ (1 - multiscaleBudget θ K B D))
      ((d / x.data.u) / (1 - multiscaleBudget θ K B D))
      (multiscaleUpdatedDegree x.data.degrees i (D / (2432 * K))
        (multiscaleBudget θ K B D)) n) : JNVPMultiscaleState.{u} R d θ K B n (t + 1) where
  Carrier := H
  data := x.data.advance i D hK hB hθ hθmax hD hκ hκmax
  generators := T
  justNonVP := hH
  symmetric := hsym
  generates := hgen
  growth := by
    simpa only [MultiscaleRecursionState.advance, ← Real.rpow_mul (by linarith : 0 ≤ R),
      div_div] using hnew

/-- The non-VP half of multiscale degree induction. Every next group is the
actual JNVP quotient supplied by the checked group-theoretic reduction. -/
theorem exists_uniform_nonVP_multiscale_degree_bound {α b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type u} [Group G] [DecidableEq G],
      ∀ (S : Finset G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
        (_hgen : Subgroup.closure (S : Set G) = ⊤) (R d : ℝ),
      (¬ IsVirtuallyPolycyclic G) → 1 ≤ d → 1 < R →
      ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d →
      (∀ {H : Type u} [Group H] [DecidableEq H],
        ∀ (U : Finset H), (∀ s ∈ U, s⁻¹ ∈ U) →
          Subgroup.closure (U : Set H) = ⊤ → (¬ IsVirtuallyPolycyclic H) →
          ∀ r : ℝ, 1 < r → b * (Real.log r) ^ α ≤
            Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) →
      Real.log R < C * d ^ (2 / α + 1 / (n : ℝ)) := by
  let A := multiscaleInitialPotentialFactor n
  let θ : ℝ := 0.00000001
  have hA : 1 ≤ A := multiscaleInitialPotentialFactor_ge_one hn
  obtain ⟨C, hC, hstep⟩ := exists_uniform_JNVP_multiscale_step (θ := θ) hα hαmax hA
    (by norm_num [θ]) (by norm_num [θ]) hb n hn
  refine ⟨C, hC, ?_⟩
  intro G _ _ S hsym hgen R d hnonVP hd hR hvol hgrowth
  let K := (20480 * d) ^ (1 / (n : ℝ))
  let B := A * d
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  by_contra hfalse
  have hscale : C * d ^ (2 / α + 1 / (n : ℝ)) ≤ Real.log R := le_of_not_gt hfalse
  have hnext : ∀ t : ℕ, ∀ x : JNVPMultiscaleState.{u} R d θ K B n t,
      Nonempty (JNVPMultiscaleState.{u} R d θ K B n (t + 1)) := by
    intro t x
    classical
    let : Group x.Carrier := x.group
    let : DecidableEq x.Carrier := x.decEq
    let : MeasurableSpace x.Carrier := ⊤
    obtain ⟨_, hu, _⟩ := x.control hR hK hB (by norm_num [θ]) (by norm_num [θ])
    have houter := multiscale_outer_degree_stability (by linarith : 0 ≤ d) hu x.data.u_max
    have hlogs := multiscale_log_radius_stability hR.le hu x.data.u_max
    have hrunning : 1 < R ^ x.data.u := Real.one_lt_rpow hR x.data.u_pos
    obtain ⟨i, hi, D, hD, _, hκ, hκmax, N, _, _, _, _, M, hM,
      V, hJNVP, hsymV, hgenV, hnew, _⟩ :=
      hstep x.generators d (Real.log R) (R ^ x.data.u) (d / x.data.u) x.data.degrees
        x.justNonVP x.symmetric x.generates hd hscale hrunning.le (hd.trans houter.1)
        (by nlinarith [houter.2]) hlogs.1 hlogs.2 x.growth
        (fun U hs hg r hr => hgrowth U hs hg x.justNonVP.1 r hr)
    let := hM
    let : DecidableEq (N ⧸ M) := Classical.decEq _
    have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact ⟨x.advance ⟨i, hi⟩ D hR hK hB (by norm_num [θ]) (by norm_num [θ])
      hDreal hκ.le (hκmax.trans_lt (by norm_num : (0.001 : ℝ) < 1))
      V hJNVP hsymV hgenV hnew⟩
  have hstates : ∀ t : ℕ, Nonempty (JNVPMultiscaleState.{u} R d θ K B n t) := by
    intro t
    induction t with
    | zero => exact exists_initial_JNVP_multiscale_state S hnonVP hsym hgen hR.le hvol θ K n
    | succ t ih =>
      obtain ⟨x⟩ := ih
      exact hnext t x
  obtain ⟨t, ht⟩ := exists_nat_gt (4864 * K * B)
  obtain ⟨x⟩ := hstates t
  have hbound := (x.control hR hK hB (by norm_num [θ]) (by norm_num [θ])).2.2
  exact (not_lt_of_ge hbound) ht

end Vtlean.Finitary
