import Vtlean.CarneVaropoulosSpectral
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite-ball compression of the transition operator

For a base vertex `v` and radius `R`, this file compresses the transition kernel of a
`VTGraph` to the finite ball `B(v,R)`.  The compressed kernel is a finite symmetric
substochastic matrix.  Its matrix-vector operator is self-adjoint for the standard finite
pairing and is an `ℓ²` contraction.

Up to time `R`, applying the compressed operator to the point mass at `v` gives exactly the
restriction of the original random-walk law to `B(v,R)`.  Thus the finite compression loses
no coefficient needed in an `R`-step Carne--Varopoulos argument.
-/

open scoped ENNReal Matrix ProbabilityTheory

namespace Vtlean

namespace FiniteSubstochastic

variable {ι : Type*} [Fintype ι]

/-- A finite kernel which is nonnegative and substochastic in both variables contracts the
sum of squares.  This is the finite-dimensional Schur/Jensen estimate, stated independently
of graphs for reuse in the Carne--Varopoulos argument. -/
theorem sum_sq_mulVec_le (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ 1)
    (hcol : ∀ j, ∑ i, K i j ≤ 1)
    (f : ι → ℝ) :
    ∑ i, (K.mulVec f i) ^ 2 ≤ ∑ i, (f i) ^ 2 := by
  classical
  have hpoint : ∀ i,
      (∑ j, K i j * f j) ^ 2 ≤ ∑ j, K i j * (f j) ^ 2 := by
    intro i
    have hcs :
        (∑ j, K i j * f j) ^ 2 ≤
          (∑ j, K i j) * ∑ j, K i j * (f j) ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (s := Finset.univ)
        (r := fun j => K i j * f j)
        (f := fun j => K i j)
        (g := fun j => K i j * (f j) ^ 2) ?_ ?_ ?_
      · intro j _
        exact hK i j
      · intro j _
        exact mul_nonneg (hK i j) (sq_nonneg (f j))
      · intro j _
        ring_nf
        exact le_refl _
    exact hcs.trans (by
      have hnonneg : 0 ≤ ∑ j, K i j * (f j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg (f j))
      simpa using mul_le_mul_of_nonneg_right (hrow i) hnonneg)
  calc
    ∑ i, (K.mulVec f i) ^ 2 = ∑ i, (∑ j, K i j * f j) ^ 2 := by
      rfl
    _ ≤ ∑ i, ∑ j, K i j * (f j) ^ 2 :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ j, (f j) ^ 2 * ∑ i, K i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, (f j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa using mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg (f j))

end FiniteSubstochastic

namespace VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (Γ : Vtlean.VTGraph V)

/-- The finite set underlying the ball `B(v,R)`. -/
noncomputable def ballFinset (v : V) (R : ℕ) : Finset V :=
  (Γ.ball_finite v R).toFinset

@[simp] theorem mem_ballFinset (v w : V) (R : ℕ) :
    w ∈ Γ.ballFinset v R ↔ w ∈ Γ.ball v R := by
  simp [ballFinset]

/-- The finite type of vertices in `B(v,R)`. -/
noncomputable abbrev BallVertex (v : V) (R : ℕ) :=
  ↥(Γ.ballFinset v R)

noncomputable instance instFintypeBallVertex (v : V) (R : ℕ) :
    Fintype (Γ.BallVertex v R) := by
  unfold BallVertex
  infer_instance

noncomputable instance instDecidableEqBallVertex (v : V) (R : ℕ) :
    DecidableEq (Γ.BallVertex v R) := Classical.decEq _

/-- The centre, regarded as a vertex of every ball around itself. -/
noncomputable def ballCenter (v : V) (R : ℕ) : Γ.BallVertex v R :=
  ⟨v, by
    rw [Γ.mem_ballFinset]
    change Γ.toSimpleGraph.dist v v ≤ R
    simp⟩

/-- Summing over the finite ball type is the same as summing over its ambient `Finset`. -/
theorem sum_ballVertex (v : V) (R : ℕ) (f : V → ℝ) :
    (∑ x : Γ.BallVertex v R, f x) = ∑ x ∈ Γ.ballFinset v R, f x := by
  classical
  unfold BallVertex
  exact Finset.sum_finset_coe f (Γ.ballFinset v R)

/-- The transition kernel compressed to `B(v,R)`.  Transitions which leave the ball are
killed, so the rows may have sum strictly less than one near the boundary. -/
noncomputable def finiteBallKernel (v : V) (R : ℕ) :
    Matrix (Γ.BallVertex v R) (Γ.BallVertex v R) ℝ :=
  fun x y => Γ.ν x y

@[simp] theorem finiteBallKernel_apply (v : V) (R : ℕ)
    (x y : Γ.BallVertex v R) :
    Γ.finiteBallKernel v R x y = Γ.ν x y := rfl

/-- The compressed kernel is entrywise nonnegative. -/
theorem finiteBallKernel_nonneg (v : V) (R : ℕ)
    (x y : Γ.BallVertex v R) :
    0 ≤ Γ.finiteBallKernel v R x y :=
  Γ.ν_nonneg x y

/-- The sum of the weights over any finite set of possible destinations is at most one. -/
theorem sum_ν_finset_le_one (x : V) (S : Finset V) :
    ∑ y ∈ S, Γ.ν x y ≤ 1 := by
  classical
  let N := Γ.neighborFinset x
  have hS_union :
      ∑ y ∈ S, Γ.ν x y ≤ ∑ y ∈ S ∪ N, Γ.ν x y := by
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun y _ _ => Γ.ν_nonneg x y)
  have hN_union :
      ∑ y ∈ N, Γ.ν x y = ∑ y ∈ S ∪ N, Γ.ν x y := by
    apply Finset.sum_subset Finset.subset_union_right
    intro y hy hN
    apply Γ.ν_eq_zero_of_not_adj
    simpa [N, Γ.mem_neighborFinset] using hN
  calc
    ∑ y ∈ S, Γ.ν x y ≤ ∑ y ∈ S ∪ N, Γ.ν x y := hS_union
    _ = ∑ y ∈ N, Γ.ν x y := hN_union.symm
    _ = 1 := by simpa [N] using Γ.ν_sum_one_finset x

/-- Every row of the compressed transition kernel has sum at most one. -/
theorem finiteBallKernel_rowSum_le_one (v : V) (R : ℕ)
    (x : Γ.BallVertex v R) :
    ∑ y, Γ.finiteBallKernel v R x y ≤ 1 := by
  change (∑ y : Γ.BallVertex v R, Γ.ν x y) ≤ 1
  rw [Γ.sum_ballVertex]
  exact Γ.sum_ν_finset_le_one x (Γ.ballFinset v R)

/-- Symmetry of the compressed kernel. -/
theorem finiteBallKernel_symm (v : V) (R : ℕ)
    (x y : Γ.BallVertex v R) :
    Γ.finiteBallKernel v R x y = Γ.finiteBallKernel v R y x :=
  Γ.ν_symm x y

/-- Every column of the compressed transition kernel has sum at most one. -/
theorem finiteBallKernel_colSum_le_one (v : V) (R : ℕ)
    (y : Γ.BallVertex v R) :
    ∑ x, Γ.finiteBallKernel v R x y ≤ 1 := by
  calc
    ∑ x, Γ.finiteBallKernel v R x y =
        ∑ x, Γ.finiteBallKernel v R y x := by
      apply Finset.sum_congr rfl
      intro x _
      exact Γ.finiteBallKernel_symm v R x y
    _ ≤ 1 := Γ.finiteBallKernel_rowSum_le_one v R y

/-- The compressed transition operator on real-valued functions on the finite ball. -/
noncomputable def finiteBallTransition (v : V) (R : ℕ) :
    Module.End ℝ (Γ.BallVertex v R → ℝ) :=
  (Γ.finiteBallKernel v R).mulVecLin

@[simp] theorem finiteBallTransition_apply (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) (x : Γ.BallVertex v R) :
    Γ.finiteBallTransition v R f x =
      ∑ y : Γ.BallVertex v R, Γ.ν (x : V) (y : V) * f y := by
  rfl

/-- The standard bilinear pairing on the finite ball. -/
noncomputable def finiteBallPair (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) : ℝ :=
  ∑ x, f x * g x

/-- The standard pairing, bundled as a bilinear map. -/
noncomputable def finiteBallPairLM (v : V) (R : ℕ) :
    (Γ.BallVertex v R → ℝ) →ₗ[ℝ]
      (Γ.BallVertex v R → ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g => Γ.finiteBallPair v R f g
      map_add' := by
        intro g h
        simp [finiteBallPair, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c g
        simp [finiteBallPair, Finset.mul_sum, mul_left_comm] }
  map_add' f g := by
    ext h
    simp [finiteBallPair, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp [finiteBallPair, Finset.mul_sum, mul_comm, mul_left_comm]

@[simp] theorem finiteBallPairLM_apply (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPairLM v R f g = Γ.finiteBallPair v R f g := rfl

/-- Symmetry of the standard pairing. -/
theorem finiteBallPair_comm (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPair v R f g = Γ.finiteBallPair v R g f := by
  unfold finiteBallPair
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

/-- Finite-sum Cauchy--Schwarz for the standard pairing. -/
theorem finiteBallPairLM_sq_le (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) :
    (Γ.finiteBallPairLM v R f g) ^ 2 ≤
      Γ.finiteBallPairLM v R f f * Γ.finiteBallPairLM v R g g := by
  classical
  simpa [finiteBallPairLM_apply, finiteBallPair, pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) f g)

/-- A coordinate square is bounded by the squared `ℓ²` norm. -/
theorem sq_apply_le_finiteBallPairLM_self (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) (x : Γ.BallVertex v R) :
    (f x) ^ 2 ≤ Γ.finiteBallPairLM v R f f := by
  rw [finiteBallPairLM_apply, finiteBallPair]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y => (f y) ^ 2) (fun y _ => sq_nonneg (f y)) (Finset.mem_univ x)
  simpa [pow_two] using h

/-- The compressed transition operator is self-adjoint for the standard pairing. -/
theorem finiteBallTransition_selfAdjoint (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPair v R (Γ.finiteBallTransition v R f) g =
      Γ.finiteBallPair v R f (Γ.finiteBallTransition v R g) := by
  classical
  simp only [finiteBallPair, Γ.finiteBallTransition_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Γ.ν_symm x y]
  ring

/-- The self-adjointness statement through the bundled bilinear pairing. -/
theorem finiteBallTransition_selfAdjointLM (v : V) (R : ℕ)
    (f g : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPairLM v R (Γ.finiteBallTransition v R f) g =
      Γ.finiteBallPairLM v R f (Γ.finiteBallTransition v R g) := by
  simpa using Γ.finiteBallTransition_selfAdjoint v R f g

/-- The standard pairing is nonnegative on the diagonal. -/
theorem finiteBallPairLM_self_nonneg (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) :
    0 ≤ Γ.finiteBallPairLM v R f f := by
  simp only [finiteBallPairLM_apply, finiteBallPair]
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)

/-- The compressed transition operator contracts the squared `ℓ²` norm. -/
theorem finiteBallTransition_sqNorm_le (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPair v R (Γ.finiteBallTransition v R f)
        (Γ.finiteBallTransition v R f) ≤
      Γ.finiteBallPair v R f f := by
  classical
  simpa [finiteBallPair, finiteBallTransition, pow_two] using
    FiniteSubstochastic.sum_sq_mulVec_le
      (Γ.finiteBallKernel v R)
      (Γ.finiteBallKernel_nonneg v R)
      (Γ.finiteBallKernel_rowSum_le_one v R)
      (Γ.finiteBallKernel_colSum_le_one v R) f

/-- The contraction statement through the bundled bilinear pairing. -/
theorem finiteBallTransition_sqNorm_leLM (v : V) (R : ℕ)
    (f : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPairLM v R (Γ.finiteBallTransition v R f)
        (Γ.finiteBallTransition v R f) ≤
      Γ.finiteBallPairLM v R f f := by
  simpa using Γ.finiteBallTransition_sqNorm_le v R f

/-- The restriction of the `k`-step real walk kernel to the finite ball. -/
noncomputable def finiteBallWalk (v : V) (R k : ℕ) :
    Γ.BallVertex v R → ℝ :=
  fun x => Γ.walkFinsupp k v x

@[simp] theorem finiteBallWalk_apply (v : V) (R k : ℕ)
    (x : Γ.BallVertex v R) :
    Γ.finiteBallWalk v R k x = (Γ.walkPMF k v x).toReal := by
  rw [finiteBallWalk, Γ.walkFinsupp_apply]

/-- Up to the compression radius, the support of the `k`-step walk is contained in the
finite ball indexing the compressed operator. -/
theorem support_walkFinsupp_subset_ballFinset (v : V) (R k : ℕ) (hk : k ≤ R) :
    (Γ.walkFinsupp k v).support ⊆ Γ.ballFinset v R := by
  intro x hx
  rw [Γ.mem_ballFinset]
  have hxSupport : x ∈ (Γ.walkPMF k v).support := by
    have hx' := Γ.support_walkFinsupp_subset k v hx
    exact (Γ.support_walkPMF_finite k v).mem_toFinset.mp hx'
  have hxBall : x ∈ Γ.ball v k := Γ.support_walkPMF_subset_ball k v hxSupport
  change Γ.toSimpleGraph.dist v x ≤ R
  exact le_trans hxBall hk

/-- One compressed transition advances the restricted walk law, as long as the next time is
within the compression radius. -/
theorem finiteBallTransition_finiteBallWalk (v : V) (R k : ℕ) (hk : k + 1 ≤ R) :
    Γ.finiteBallTransition v R (Γ.finiteBallWalk v R k) =
      Γ.finiteBallWalk v R (k + 1) := by
  classical
  ext x
  rw [Γ.finiteBallTransition_apply]
  rw [show (∑ y : Γ.BallVertex v R, Γ.ν x y * Γ.finiteBallWalk v R k y) =
      ∑ y ∈ Γ.ballFinset v R, Γ.walkFinsupp k v y * Γ.ν x y by
    calc
      _ = ∑ y : Γ.BallVertex v R,
          (fun z : V => Γ.walkFinsupp k v z * Γ.ν (x : V) z) y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [finiteBallWalk]
        ring
      _ = _ := Γ.sum_ballVertex v R
        (fun z : V => Γ.walkFinsupp k v z * Γ.ν (x : V) z)]
  rw [← Γ.transitionFinsupp_apply_eq_sum_of_support_subset
    (Γ.walkFinsupp k v) (Γ.ballFinset v R)
    (Γ.support_walkFinsupp_subset_ballFinset v R k (Nat.le_trans (Nat.le_succ k) hk)) x]
  rw [Γ.transitionFinsupp_walkFinsupp]
  rfl

/-- Iteration of the compressed transition operator. -/
noncomputable def finiteBallTransitionIterate (v : V) (R : ℕ) :
    ℕ → (Γ.BallVertex v R → ℝ) → (Γ.BallVertex v R → ℝ)
  | 0, f => f
  | k + 1, f => Γ.finiteBallTransition v R
      (finiteBallTransitionIterate v R k f)

/-- Recursive iteration agrees with the power in the endomorphism algebra. -/
theorem finiteBallTransitionIterate_eq_pow_apply (v : V) (R k : ℕ)
    (f : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallTransitionIterate v R k f =
      ((Γ.finiteBallTransition v R) ^ k) f := by
  induction k with
  | zero =>
      simp [finiteBallTransitionIterate]
  | succ k ih =>
      rw [finiteBallTransitionIterate, ih, ← Module.End.mul_apply, ← pow_succ']

/-- The point mass at an arbitrary vertex of the finite ball. -/
noncomputable def finiteBallDeltaAt (v : V) (R : ℕ)
    (a : Γ.BallVertex v R) :
    Γ.BallVertex v R → ℝ :=
  Pi.single a 1

@[simp] theorem finiteBallDeltaAt_apply_same (v : V) (R : ℕ)
    (a : Γ.BallVertex v R) :
    Γ.finiteBallDeltaAt v R a a = 1 := by
  simp [finiteBallDeltaAt]

/-- Pairing a point mass on the left extracts the corresponding coordinate. -/
@[simp] theorem finiteBallPairLM_deltaAt_left (v : V) (R : ℕ)
    (a : Γ.BallVertex v R) (f : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPairLM v R (Γ.finiteBallDeltaAt v R a) f = f a := by
  classical
  simp [finiteBallPairLM_apply, finiteBallPair, finiteBallDeltaAt, Pi.single_apply]

/-- Pairing a point mass on the right extracts the corresponding coordinate. -/
@[simp] theorem finiteBallPairLM_deltaAt_right (v : V) (R : ℕ)
    (a : Γ.BallVertex v R) (f : Γ.BallVertex v R → ℝ) :
    Γ.finiteBallPairLM v R f (Γ.finiteBallDeltaAt v R a) = f a := by
  rw [finiteBallPairLM_apply, Γ.finiteBallPair_comm,
    ← finiteBallPairLM_apply, Γ.finiteBallPairLM_deltaAt_left]

/-- Every point mass has squared norm one. -/
@[simp] theorem finiteBallPairLM_deltaAt_deltaAt (v : V) (R : ℕ)
    (a : Γ.BallVertex v R) :
    Γ.finiteBallPairLM v R (Γ.finiteBallDeltaAt v R a)
      (Γ.finiteBallDeltaAt v R a) = 1 := by
  rw [Γ.finiteBallPairLM_deltaAt_left, Γ.finiteBallDeltaAt_apply_same]

/-- Applying the compressed transition to a point mass gives its kernel column. -/
@[simp] theorem finiteBallTransition_deltaAt_apply (v : V) (R : ℕ)
    (a x : Γ.BallVertex v R) :
    Γ.finiteBallTransition v R (Γ.finiteBallDeltaAt v R a) x = Γ.ν x a := by
  classical
  change (Γ.finiteBallKernel v R).mulVec (Pi.single a 1) x = Γ.ν x a
  rw [Matrix.mulVec_single_one]
  rfl

/-- The point mass at the centre of the finite ball. -/
noncomputable def finiteBallDelta (v : V) (R : ℕ) :
    Γ.BallVertex v R → ℝ :=
  Γ.finiteBallDeltaAt v R (Γ.ballCenter v R)

/-- The centre point mass as `Pi.single`. -/
theorem finiteBallDelta_eq_single (v : V) (R : ℕ) :
    Γ.finiteBallDelta v R = Pi.single (Γ.ballCenter v R) 1 := by
  rfl

@[simp] theorem finiteBallDelta_apply_center (v : V) (R : ℕ) :
    Γ.finiteBallDelta v R (Γ.ballCenter v R) = 1 := by
  simp [finiteBallDelta]

/-- The centre point mass has squared norm one. -/
@[simp] theorem finiteBallPairLM_delta_delta (v : V) (R : ℕ) :
    Γ.finiteBallPairLM v R (Γ.finiteBallDelta v R)
      (Γ.finiteBallDelta v R) = 1 := by
  exact Γ.finiteBallPairLM_deltaAt_deltaAt v R (Γ.ballCenter v R)

/-- Applying the compressed transition to the centre point mass gives the corresponding
one-step kernel column. -/
@[simp] theorem finiteBallTransition_delta_apply (v : V) (R : ℕ)
    (x : Γ.BallVertex v R) :
    Γ.finiteBallTransition v R (Γ.finiteBallDelta v R) x = Γ.ν x v := by
  rw [finiteBallDelta, Γ.finiteBallTransition_deltaAt_apply]
  rfl

/-- The zero-step restricted walk is the point mass at the centre. -/
theorem finiteBallWalk_zero (v : V) (R : ℕ) :
    Γ.finiteBallWalk v R 0 = Γ.finiteBallDelta v R := by
  classical
  ext x
  change (PMF.pure v (x : V)).toReal =
    (Pi.single (Γ.ballCenter v R) (1 : ℝ) : Γ.BallVertex v R → ℝ) x
  by_cases h : x = Γ.ballCenter v R
  · subst x
    have hc : ((Γ.ballCenter v R : Γ.BallVertex v R) : V) = v := rfl
    rw [hc]
    rw [PMF.pure_apply_self]
    simp
  · have hxne : (x : V) ≠ v := by
      intro hx
      apply h
      apply Subtype.ext
      exact hx
    rw [PMF.pure_apply_of_ne _ _ hxne]
    simp [h]

/-- Up to time `R`, iterating the compressed transition matrix on the centre point mass gives
exactly the original walk kernel. -/
theorem finiteBallTransitionIterate_delta (v : V) (R k : ℕ) (hk : k ≤ R) :
    Γ.finiteBallTransitionIterate v R k (Γ.finiteBallDelta v R) =
      Γ.finiteBallWalk v R k := by
  induction k with
  | zero =>
      rw [finiteBallTransitionIterate, Γ.finiteBallWalk_zero]
  | succ k ih =>
      rw [finiteBallTransitionIterate, ih (Nat.le_trans (Nat.le_succ k) hk)]
      exact Γ.finiteBallTransition_finiteBallWalk v R k hk

@[simp] theorem finiteBallTransitionIterate_delta_apply (v : V) (R k : ℕ)
    (hk : k ≤ R) (x : Γ.BallVertex v R) :
    Γ.finiteBallTransitionIterate v R k (Γ.finiteBallDelta v R) x =
      (Γ.walkPMF k v x).toReal := by
  rw [Γ.finiteBallTransitionIterate_delta v R k hk, Γ.finiteBallWalk_apply]

/-- Kernel-power agreement in the endomorphism algebra: up to time `R`, the `k`-th power
of the compressed transition applied to the centre point mass is the original walk kernel. -/
theorem finiteBallTransition_pow_delta_apply (v : V) (R k : ℕ)
    (hk : k ≤ R) (x : Γ.BallVertex v R) :
    ((Γ.finiteBallTransition v R) ^ k) (Γ.finiteBallDelta v R) x =
      (Γ.walkPMF k v x).toReal := by
  rw [← Γ.finiteBallTransitionIterate_eq_pow_apply]
  exact Γ.finiteBallTransitionIterate_delta_apply v R k hk x

/-- Matrix-entry form of kernel-power agreement. -/
theorem finiteBallKernel_pow_apply_center (v : V) (R k : ℕ)
    (hk : k ≤ R) (x : Γ.BallVertex v R) :
    (Γ.finiteBallKernel v R ^ k) x (Γ.ballCenter v R) =
      (Γ.walkPMF k v x).toReal := by
  classical
  have h := Γ.finiteBallTransition_pow_delta_apply v R k hk x
  change (((Γ.finiteBallKernel v R).mulVecLin) ^ k)
      (Γ.finiteBallDelta v R) x = (Γ.walkPMF k v x).toReal at h
  rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, Γ.finiteBallDelta_eq_single,
    Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h
  exact h

/-- Finite propagation from the centre: a `k`-th power coefficient vanishes beyond graph
distance `k`. -/
theorem finiteBallKernel_pow_apply_center_eq_zero (v : V) (R k : ℕ)
    (hk : k ≤ R) (x : Γ.BallVertex v R)
    (hfar : k < Γ.toSimpleGraph.dist v x) :
    (Γ.finiteBallKernel v R ^ k) x (Γ.ballCenter v R) = 0 := by
  rw [Γ.finiteBallKernel_pow_apply_center v R k hk x]
  have hzero : Γ.walkPMF k v x = 0 := by
    by_contra hne
    have hxSupport : (x : V) ∈ (Γ.walkPMF k v).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hxBall : (x : V) ∈ Γ.ball v k :=
      Γ.support_walkPMF_subset_ball k v hxSupport
    exact (not_le_of_gt hfar) hxBall
  rw [hzero]
  simp

end VTGraph

end Vtlean
