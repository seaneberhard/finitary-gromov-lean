import Vtlean.FiniteBallCarneVaropoulos
import Vtlean.ChebyshevRademacher

/-!
# The Carne--Varopoulos estimate

This file assembles the finite-dimensional proof of the pointwise Carne--Varopoulos bound.
For a walk of length `n`, the transition kernel is compressed to the finite ball `B(v,n)`.
The compressed operator is a symmetric `ℓ²` contraction and its first `n` powers agree with
the original walk kernel.  The algebraic Chebyshev--Rademacher identity, finite propagation,
and the elementary Rademacher tail bound then give

`walkPMF n v w ≤ 2 * exp (-dist(v,w)^2 / (2n))`.

No infinite-dimensional completion or spectral theorem is used.
-/

open scoped ENNReal Matrix ProbabilityTheory
open Polynomial Polynomial.Chebyshev

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (Γ : Vtlean.VTGraph V)

/-- The Chebyshev polynomial of the compressed transition operator. -/
noncomputable def finiteBallChebyshev (v : V) (R k : ℕ) :
    Module.End ℝ (Γ.BallVertex v R → ℝ) :=
  aeval (Γ.finiteBallTransition v R) (T ℝ (k : ℤ))

@[simp] theorem finiteBallChebyshev_zero (v : V) (R : ℕ) :
    Γ.finiteBallChebyshev v R 0 = LinearMap.id := by
  simpa [finiteBallChebyshev, Module.End.one_eq_id]

@[simp] theorem finiteBallChebyshev_one (v : V) (R : ℕ) :
    Γ.finiteBallChebyshev v R 1 = Γ.finiteBallTransition v R := by
  simp [finiteBallChebyshev]

/-- The evaluated Chebyshev recurrence, in the pointwise form used for finite propagation. -/
theorem finiteBallChebyshev_add_two_apply (v : V) (R k : ℕ)
    (f : Γ.BallVertex v R → ℝ) (x : Γ.BallVertex v R) :
    Γ.finiteBallChebyshev v R (k + 2) f x =
      2 * Γ.finiteBallTransition v R
          (Γ.finiteBallChebyshev v R (k + 1) f) x -
        Γ.finiteBallChebyshev v R k f x := by
  change aeval (Γ.finiteBallTransition v R) (T ℝ ((k + 2 : ℕ) : ℤ)) f x = _
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, T_add_two]
  simp only [map_sub, map_mul, map_ofNat, aeval_X, LinearMap.sub_apply,
    Module.End.mul_apply]
  simp only [Module.End.ofNat_apply, two_nsmul, Pi.add_apply, Pi.sub_apply]
  simp only [finiteBallChebyshev, Nat.cast_add, Nat.cast_one]
  ring

/-- A nearest-neighbour operator applied at distance greater than `k+1` only sees values at
distance greater than `k`. -/
theorem finiteBallTransition_eq_zero_of_forall_dist_gt (v : V) (R k : ℕ)
    (f : Γ.BallVertex v R → ℝ)
    (hf : ∀ y : Γ.BallVertex v R,
      k < Γ.toSimpleGraph.dist v y → f y = 0)
    (x : Γ.BallVertex v R)
    (hx : k + 1 < Γ.toSimpleGraph.dist v x) :
    Γ.finiteBallTransition v R f x = 0 := by
  classical
  rw [Γ.finiteBallTransition_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hν : Γ.ν x y = 0
  · simp [hν]
  have hadj : Γ.toSimpleGraph.Adj x y := by
    by_contra hnadj
    exact hν (Γ.ν_eq_zero_of_not_adj hnadj)
  have hyfar : k < Γ.toSimpleGraph.dist v y := by
    by_contra hnot
    have hy : Γ.toSimpleGraph.dist v y ≤ k := Nat.le_of_not_gt hnot
    have hxy : Γ.toSimpleGraph.dist y x = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    have hdist : Γ.toSimpleGraph.dist v x ≤ k + 1 := by
      calc
        Γ.toSimpleGraph.dist v x ≤
            Γ.toSimpleGraph.dist v y + Γ.toSimpleGraph.dist y x :=
          hadj.symm.reachable.dist_triangle_right v
        _ ≤ k + 1 := by omega
    exact (not_le_of_gt hx) hdist
  rw [hf y hyfar]
  simp

/-- Chebyshev finite propagation from the centre of the compressed ball. -/
theorem finiteBallChebyshev_delta_eq_zero_of_lt_dist (v : V) (R k : ℕ)
    (x : Γ.BallVertex v R)
    (hfar : k < Γ.toSimpleGraph.dist v x) :
    Γ.finiteBallChebyshev v R k (Γ.finiteBallDelta v R) x = 0 := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero =>
      rw [Γ.finiteBallChebyshev_zero]
      change Γ.finiteBallDelta v R x = 0
      have hxne : x ≠ Γ.ballCenter v R := by
        intro hx
        subst x
        change 0 < Γ.toSimpleGraph.dist v v at hfar
        simp at hfar
      simp [finiteBallDelta, finiteBallDeltaAt, hxne]
  | one =>
      rw [Γ.finiteBallChebyshev_one, Γ.finiteBallTransition_delta_apply]
      apply Γ.ν_eq_zero_of_not_adj
      intro hadj
      have hdist : Γ.toSimpleGraph.dist v x = 1 := by
        apply SimpleGraph.dist_eq_one_iff_adj.mpr
        exact hadj.symm
      omega
  | more k ihk ihk1 =>
      rw [Γ.finiteBallChebyshev_add_two_apply]
      have hPk : Γ.finiteBallTransition v R
          (Γ.finiteBallChebyshev v R (k + 1) (Γ.finiteBallDelta v R)) x = 0 := by
        apply Γ.finiteBallTransition_eq_zero_of_forall_dist_gt v R (k + 1)
        · intro y hy
          exact ihk1 y hy
        · simpa [Nat.add_assoc] using hfar
      have hk : Γ.finiteBallChebyshev v R k (Γ.finiteBallDelta v R) x = 0 :=
        ihk x (by omega)
      rw [hPk, hk]
      ring

/-- Every matrix coefficient of a Chebyshev polynomial of the compressed transition, applied
to a point mass, has absolute value at most one. -/
theorem abs_finiteBallChebyshev_delta_apply_le_one (v : V) (R k : ℕ)
    (x : Γ.BallVertex v R) :
    |Γ.finiteBallChebyshev v R k (Γ.finiteBallDelta v R) x| ≤ 1 := by
  classical
  let g := Γ.finiteBallChebyshev v R k (Γ.finiteBallDelta v R)
  have hcontract :
      Γ.finiteBallPairLM v R g g ≤ 1 := by
    calc
      Γ.finiteBallPairLM v R g g ≤
          Γ.finiteBallPairLM v R (Γ.finiteBallDelta v R)
            (Γ.finiteBallDelta v R) := by
        exact Vtlean.aeval_chebyshev_T_contracts
          (Γ.finiteBallPairLM v R) (Γ.finiteBallTransition v R)
          (Γ.finiteBallTransition_selfAdjointLM v R)
          (Γ.finiteBallTransition_sqNorm_leLM v R) k
          (Γ.finiteBallDelta v R)
      _ = 1 := Γ.finiteBallPairLM_delta_delta v R
  have hcoord : (g x) ^ 2 ≤ Γ.finiteBallPairLM v R g g := by
    exact Γ.sq_apply_le_finiteBallPairLM_self v R g x
  exact (sq_le_one_iff_abs_le_one (g x)).mp (hcoord.trans hcontract)

/-- Evaluation at a fixed vector and coordinate as an additive homomorphism. -/
noncomputable def endApplyAddHom (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) (x : Γ.BallVertex v R) :
    Module.End ℝ (Γ.BallVertex v R → ℝ) →+ ℝ where
  toFun A := A f x
  map_zero' := by simp
  map_add' A B := by simp

/-- Pull the scalar factor `2^n` out of an endomorphism power, after evaluation. -/
theorem two_mul_end_pow_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Module.End ℝ E) (n : ℕ) (f : E) :
    ((2 * P) ^ n) f = (2 : ℝ) ^ n • ((P ^ n) f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rw [Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_smul,
        pow_succ, Module.End.mul_apply]
      congr 1

/-- The scalar coefficient form of the Chebyshev--Rademacher identity. -/
theorem rademacherSum_finiteBallChebyshev_delta (v : V) (n : ℕ)
    (x : Γ.BallVertex v n) :
    Vtlean.rademacherSum n
        (fun k => aeval (Γ.finiteBallTransition v n) (T ℝ k)
          (Γ.finiteBallDelta v n) x) =
      (2 : ℝ) ^ n * (Γ.walkPMF n v x).toReal := by
  let F := Γ.endApplyAddHom v n (Γ.finiteBallDelta v n) x
  have hid := Vtlean.rademacherSum_aeval_chebyshev_T ℝ
    (Γ.finiteBallTransition v n) n
  have happ := congrArg F hid
  rw [Vtlean.map_rademacherSum] at happ
  have hpow :
      F ((2 * Γ.finiteBallTransition v n) ^ n) =
        (2 : ℝ) ^ n *
          (((Γ.finiteBallTransition v n) ^ n) (Γ.finiteBallDelta v n) x) := by
    dsimp [F, endApplyAddHom]
    rw [two_mul_end_pow_apply]
    rfl
  rw [hpow, Γ.finiteBallTransition_pow_delta_apply v n n le_rfl x] at happ
  exact happ

/-- The compressed Chebyshev coefficient is pointwise dominated by the indicator of the
Rademacher tail at the graph distance. -/
theorem abs_finiteBallChebyshev_delta_le_tailIndicator (v : V) (R : ℕ)
    (x : Γ.BallVertex v R) (k : ℤ) :
    |aeval (Γ.finiteBallTransition v R) (T ℝ k)
        (Γ.finiteBallDelta v R) x| ≤
      if (Γ.toSimpleGraph.dist v x : ℤ) ≤ |k| then 1 else 0 := by
  by_cases hk : (Γ.toSimpleGraph.dist v x : ℤ) ≤ |k|
  · rw [if_pos hk]
    rw [← T_natAbs ℝ k]
    exact Γ.abs_finiteBallChebyshev_delta_apply_le_one v R k.natAbs x
  · rw [if_neg hk]
    have hfar : k.natAbs < Γ.toSimpleGraph.dist v x := by
      have hint : |k| < (Γ.toSimpleGraph.dist v x : ℤ) := lt_of_not_ge hk
      have hcast : (k.natAbs : ℤ) < (Γ.toSimpleGraph.dist v x : ℤ) := by
        simpa only [Int.natCast_natAbs] using hint
      exact_mod_cast hcast
    have hzero := Γ.finiteBallChebyshev_delta_eq_zero_of_lt_dist
      v R k.natAbs x hfar
    change aeval (Γ.finiteBallTransition v R) (T ℝ (k.natAbs : ℤ))
      (Γ.finiteBallDelta v R) x = 0 at hzero
    rw [T_natAbs] at hzero
    rw [hzero, abs_zero]

/-- The pointwise Carne--Varopoulos estimate for every weighted vertex-transitive graph in the
project's model. -/
theorem hasCarneVaropoulosBound : Γ.HasCarneVaropoulosBound := by
  intro n hn v w
  by_cases hfar : n < Γ.toSimpleGraph.dist v w
  · have hzero : Γ.walkPMF n v w = 0 := by
      by_contra hne
      have hwSupport : w ∈ (Γ.walkPMF n v).support :=
        (PMF.mem_support_iff _ _).mpr hne
      have hwBall : w ∈ Γ.ball v n :=
        Γ.support_walkPMF_subset_ball n v hwSupport
      exact (not_le_of_gt hfar) hwBall
    rw [hzero]
    positivity
  · have hw : Γ.toSimpleGraph.dist v w ≤ n := Nat.le_of_not_gt hfar
    let x : Γ.BallVertex v n := ⟨w, by
      rw [Γ.mem_ballFinset]
      exact hw⟩
    let f : ℤ → ℝ := fun k =>
      aeval (Γ.finiteBallTransition v n) (T ℝ k)
        (Γ.finiteBallDelta v n) x
    have hsum : Vtlean.rademacherSum n f =
        (2 : ℝ) ^ n * (Γ.walkPMF n v w).toReal := by
      simpa [f, x] using Γ.rademacherSum_finiteBallChebyshev_delta v n x
    have habs : |Vtlean.rademacherSum n f| ≤
        Vtlean.rademacherTailMass n (Γ.toSimpleGraph.dist v w) := by
      apply Vtlean.abs_rademacherSum_le_tailMass
      intro k
      simpa [f, x] using
        Γ.abs_finiteBallChebyshev_delta_le_tailIndicator v n x k
    have hwalk : (Γ.walkPMF n v w).toReal ≤
        Vtlean.rademacherTailMass n (Γ.toSimpleGraph.dist v w) /
          (2 : ℝ) ^ n := by
      have hnonneg : 0 ≤ (Γ.walkPMF n v w).toReal := ENNReal.toReal_nonneg
      rw [hsum, abs_of_nonneg (mul_nonneg (by positivity) hnonneg)] at habs
      exact (le_div_iff₀ (pow_pos (by norm_num) n)).2
        (by simpa [mul_comm] using habs)
    exact hwalk.trans
      (Vtlean.rademacherTailMass_div_two_pow_le
        n (Γ.toSimpleGraph.dist v w) hn)

end Vtlean.VTGraph
