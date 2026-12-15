import Vtlean.CarneVaropoulos
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Algebraic transition operator for the Carne--Varopoulos proof

This file develops the finitely-supported, matrix-free transition operator associated to a
`VTGraph`.  It is the algebraic core of the spectral proof of the Carne--Varopoulos estimate:
the operator is symmetric, and its powers applied to a point mass are exactly the real-valued
random-walk kernels.

The results below isolate the graph-specific algebra used by the completed finite-dimensional
proof.  `FiniteBallCarneVaropoulos.lean` compresses the walk to a finite ball and proves the
required `ℓ²` contraction, while `ChebyshevRademacher.lean` and `CarneVaropoulosProof.lean`
supply the algebraic Chebyshev argument and the simple-walk tail estimate.
-/

open scoped ENNReal ProbabilityTheory

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (Γ : Vtlean.VTGraph V)

/-- The finitely-supported column of the transition kernel based at `w`. -/
noncomputable def transitionColumn (w : V) : V →₀ ℝ :=
  Finsupp.onFinset (Γ.neighborFinset w) (fun u => Γ.ν u w) (fun u hu => by
    rw [Γ.mem_neighborFinset]
    by_contra h
    apply hu
    apply Γ.ν_eq_zero_of_not_adj
    intro huw
    exact h ((Γ.toSimpleGraph.adj_comm u w).mp huw))

@[simp] theorem transitionColumn_apply (w u : V) : Γ.transitionColumn w u = Γ.ν u w := by
  rfl

/-- The transition operator as a real linear map on finitely-supported functions. -/
noncomputable def transitionFinsuppLM : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) :=
  Finsupp.lsum ℝ fun w =>
    { toFun := fun a => a • Γ.transitionColumn w
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => by simp [mul_smul] }

/-- The transition operator on finitely-supported real functions.  We use the column convention,
so it evolves a finitely-supported mass distribution forward by one step. -/
noncomputable def transitionFinsupp (f : V →₀ ℝ) : V →₀ ℝ :=
  Γ.transitionFinsuppLM f

@[simp] theorem transitionFinsupp_apply (f : V →₀ ℝ) (u : V) :
    Γ.transitionFinsupp f u = ∑ w ∈ f.support, f w * Γ.ν u w := by
  classical
  rw [transitionFinsupp, transitionFinsuppLM, Finsupp.lsum_apply, Finsupp.sum]
  simp [Γ.transitionColumn_apply]

@[simp] theorem transitionFinsupp_single (w : V) (a : ℝ) :
    Γ.transitionFinsupp (Finsupp.single w a) = a • Γ.transitionColumn w := by
  classical
  simp [transitionFinsupp, transitionFinsuppLM]

/-- The algebraic `ℓ²` pairing of two finitely-supported real functions. -/
noncomputable def finsuppPair (f g : V →₀ ℝ) : ℝ :=
  f.sum fun v a => a * g v

@[simp] theorem finsuppPair_zero_left (g : V →₀ ℝ) : finsuppPair 0 g = 0 := by
  simp [finsuppPair]

@[simp] theorem finsuppPair_zero_right (f : V →₀ ℝ) : finsuppPair f 0 = 0 := by
  classical
  simp [finsuppPair]

theorem finsuppPair_add_left (f g h : V →₀ ℝ) :
    finsuppPair (f + g) h = finsuppPair f h + finsuppPair g h := by
  unfold finsuppPair
  exact Finsupp.sum_add_index' (fun _ => zero_mul _)
    (fun _ b₁ b₂ => add_mul b₁ b₂ _)

theorem finsuppPair_add_right (f g h : V →₀ ℝ) :
    finsuppPair f (g + h) = finsuppPair f g + finsuppPair f h := by
  classical
  simp [finsuppPair, mul_add, Finset.sum_add_distrib]

@[simp] theorem finsuppPair_single_left (v : V) (a : ℝ) (g : V →₀ ℝ) :
    finsuppPair (Finsupp.single v a) g = a * g v := by
  unfold finsuppPair
  exact Finsupp.sum_single_index (zero_mul (g v))

@[simp] theorem finsuppPair_single_right (f : V →₀ ℝ) (v : V) (a : ℝ) :
    finsuppPair f (Finsupp.single v a) = f v * a := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [finsuppPair_add_left, hf, hg, Finsupp.add_apply, add_mul]
  | single w b =>
      rw [finsuppPair_single_left]
      by_cases h : w = v
      · subst w
        simp
      · simp [Finsupp.single_apply, h, Ne.symm h]

/-- Symmetry of the algebraic pairing. -/
theorem finsuppPair_comm (f g : V →₀ ℝ) : finsuppPair f g = finsuppPair g f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
      rw [finsuppPair_add_left, finsuppPair_add_right, hf₁, hf₂]
  | single v a =>
      rw [finsuppPair_single_left, finsuppPair_single_right, mul_comm]

/-- The finitely-supported transition operator is self-adjoint for the counting-measure
pairing.  This is the exact algebraic symmetry needed before completing in `ℓ²`. -/
theorem transitionFinsupp_selfAdjoint (f g : V →₀ ℝ) :
    finsuppPair (Γ.transitionFinsupp f) g =
      finsuppPair f (Γ.transitionFinsupp g) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [transitionFinsupp, transitionFinsuppLM]
  | add f₁ f₂ hf₁ hf₂ =>
      have hT : Γ.transitionFinsupp (f₁ + f₂) =
          Γ.transitionFinsupp f₁ + Γ.transitionFinsupp f₂ := by
        change Γ.transitionFinsuppLM (f₁ + f₂) =
          Γ.transitionFinsuppLM f₁ + Γ.transitionFinsuppLM f₂
        exact map_add _ _ _
      rw [hT, finsuppPair_add_left, finsuppPair_add_left, hf₁, hf₂]
  | single v a =>
      induction g using Finsupp.induction_linear with
      | zero => simp [transitionFinsupp, transitionFinsuppLM]
      | add g₁ g₂ hg₁ hg₂ =>
          have hT : Γ.transitionFinsupp (g₁ + g₂) =
              Γ.transitionFinsupp g₁ + Γ.transitionFinsupp g₂ := by
            change Γ.transitionFinsuppLM (g₁ + g₂) =
              Γ.transitionFinsuppLM g₁ + Γ.transitionFinsuppLM g₂
            exact map_add _ _ _
          rw [hT, finsuppPair_add_right, finsuppPair_add_right, hg₁, hg₂]
      | single w b =>
          simp only [Γ.transitionFinsupp_single, finsuppPair_single_right,
            finsuppPair_single_left, Finsupp.smul_apply, smul_eq_mul,
            Γ.transitionColumn_apply]
          rw [Γ.ν_symm]
          ring

/-- A finite-support real incarnation of the `n`-step transition law. -/
noncomputable def walkFinsupp (n : ℕ) (v : V) : V →₀ ℝ :=
  Finsupp.onFinset (Γ.support_walkPMF_finite n v).toFinset
    (fun w => (Γ.walkPMF n v w).toReal) (fun w hw => by
      apply (Γ.support_walkPMF_finite n v).mem_toFinset.mpr
      rw [PMF.mem_support_iff]
      intro hzero
      apply hw
      rw [hzero]
      simp)

@[simp] theorem walkFinsupp_apply (n : ℕ) (v w : V) :
    Γ.walkFinsupp n v w = (Γ.walkPMF n v w).toReal := by
  rfl

theorem support_walkFinsupp_subset (n : ℕ) (v : V) :
    (Γ.walkFinsupp n v).support ⊆ (Γ.support_walkPMF_finite n v).toFinset := by
  exact Finsupp.support_onFinset_subset

/-- The support sum defining the transition operator may be enlarged to any finite superset. -/
theorem transitionFinsupp_apply_eq_sum_of_support_subset (f : V →₀ ℝ) (S : Finset V)
    (hfS : f.support ⊆ S) (u : V) :
    Γ.transitionFinsupp f u = ∑ w ∈ S, f w * Γ.ν u w := by
  classical
  rw [Γ.transitionFinsupp_apply]
  apply Finset.sum_subset hfS
  intro w hwS hw
  have hw0 : f w = 0 := by
    simpa [Finsupp.mem_support_iff] using hw
  simp [hw0]

/-- One application of the algebraic transition operator advances the real random-walk law by
one step. -/
theorem transitionFinsupp_walkFinsupp (n : ℕ) (v : V) :
    Γ.transitionFinsupp (Γ.walkFinsupp n v) = Γ.walkFinsupp (n + 1) v := by
  classical
  ext w
  rw [Γ.transitionFinsupp_apply_eq_sum_of_support_subset _
    (Γ.support_walkPMF_finite n v).toFinset (Γ.support_walkFinsupp_subset n v)]
  simp only [Γ.walkFinsupp_apply]
  change (∑ u ∈ (Γ.support_walkPMF_finite n v).toFinset,
      (Γ.walkPMF n v u).toReal * Γ.ν w u) =
    (((Γ.walkPMF n v).bind Γ.stepPMF) w).toReal
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun u => ne_of_lt
    (lt_of_le_of_lt
      (mul_le_mul' (PMF.coe_le_one (Γ.walkPMF n v) u)
        (PMF.coe_le_one (Γ.stepPMF u) w)) (by simp)))]
  simp_rw [ENNReal.toReal_mul]
  rw [tsum_eq_sum]
  · apply Finset.sum_congr rfl
    intro u hu
    change (Γ.walkPMF n v u).toReal * Γ.ν w u =
      (Γ.walkPMF n v u).toReal * (ENNReal.ofReal (Γ.ν u w)).toReal
    rw [ENNReal.toReal_ofReal (Γ.ν_nonneg u w), Γ.ν_symm]
  · intro u hu
    have hzero : Γ.walkPMF n v u = 0 := by
      by_contra h
      exact hu ((Γ.support_walkPMF_finite n v).mem_toFinset.mpr
        ((PMF.mem_support_iff _ _).mpr h))
    simp [hzero]

/-- Recursive iteration of the finitely-supported transition operator. -/
noncomputable def transitionIterate : ℕ → (V →₀ ℝ) → (V →₀ ℝ)
  | 0, f => f
  | n + 1, f => Γ.transitionFinsupp (transitionIterate n f)

/-- Iterating the transition operator on a point mass gives exactly the real `walkPMF` kernel. -/
theorem transitionIterate_single (n : ℕ) (v : V) :
    Γ.transitionIterate n (Finsupp.single v 1) = Γ.walkFinsupp n v := by
  induction n with
  | zero =>
      ext w
      change Finsupp.single v 1 w = (PMF.pure v w).toReal
      by_cases h : w = v
      · subst w
        rw [PMF.pure_apply_self]
        simp
      · rw [PMF.pure_apply_of_ne _ _ h]
        simp [h]
  | succ n ih =>
      rw [transitionIterate, ih, Γ.transitionFinsupp_walkFinsupp]

@[simp] theorem transitionIterate_single_apply (n : ℕ) (v w : V) :
    Γ.transitionIterate n (Finsupp.single v 1) w = (Γ.walkPMF n v w).toReal := by
  rw [Γ.transitionIterate_single, Γ.walkFinsupp_apply]

end Vtlean.VTGraph
