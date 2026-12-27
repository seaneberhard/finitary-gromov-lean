/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceBound
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators

/-! Removing one direction in the space of samples decreases all linear tests. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} {t : ℕ} {a b c d : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {U V W : A → Table I}

def Weaker (V U : A → Table I) : Prop :=
  ∀ f : Table I →ₗ[ℝ] ℝ, (∑ x, f (V x)^2) ≤ ∑ x, f (U x)^2

theorem Weaker.refl (U : A → Table I) : Weaker U U := fun _ => le_rfl
theorem Weaker.trans (a : Weaker W V) (b : Weaker V U) : Weaker W U :=
  fun f => (a f).trans (b f)

def mixture (U : A → Table I) (q : A → ℝ) : Table I := ∑ x, q x • U x
def eraseDir (U : A → Table I) (q : A → ℝ) (x : A) : Table I :=
  U x - q x • mixture U q

theorem subtract_dir (q y : A → ℝ) (unit : ∑ x, (q x)^2 = 1) :
    (∑ x, (y x-q x*(∑ z, q z*y z))^2) + (∑ z, q z*y z)^2 =
    ∑ x, (y x)^2 := by
  let w := ∑ z, q z*y z
  have h (x : A) : (y x-q x*w)^2 = (y x)^2 - q x*y x*(2*w) + q x^2*w^2 := by ring
  change (∑ x, (y x-q x*w)^2) + w^2 = _
  simp only [h, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, unit]
  change (∑ x, (y x)^2) - w*(2*w) + 1*w^2 + w^2 = _
  ring

theorem linear_drop (U : A → Table I) (q : A → ℝ)
    (unit : ∑ x, (q x)^2 = 1) (f : Table I →ₗ[ℝ] ℝ) :
    (∑ x, f (eraseDir U q x)^2) + f (mixture U q)^2 = ∑ x, f (U x)^2 := by
  simp only [eraseDir, mixture, map_sub, map_smul, map_sum, smul_eq_mul]
  exact subtract_dir q (fun x => f (U x)) unit

theorem erase_weaker (U : A → Table I) (q : A → ℝ)
    (unit : ∑ x, (q x)^2 = 1) : Weaker (eraseDir U q) U := by
  intro f
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (linear_drop U q unit f).le

def coord (x y : I) : Table I →ₗ[ℝ] ℝ where
  toFun X := X x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

def readTable (Y : Table I) : Table I →ₗ[ℝ] ℝ where
  toFun X := pair X Y
  map_add' X Z := by simp [pair, add_mul, sum_add_distrib]
  map_smul' s X := by simp [pair, mul_assoc, Finset.mul_sum]

def frontL (Y : Table I) (i j : I) : Table I →ₗ[ℝ] ℝ where
  toFun X := front X Y i j
  map_add' _ _ := by simp [front, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [front, mul_assoc, Finset.mul_sum]

def frontR (X : Table I) (i j : I) : Table I →ₗ[ℝ] ℝ where
  toFun Y := front X Y i j
  map_add' _ _ := by simp [front, mul_add, sum_add_distrib]
  map_smul' _ _ := by simp [front, mul_left_comm, Finset.mul_sum]

def backL (Y : Table I) (i j : I) : Table I →ₗ[ℝ] ℝ where
  toFun X := back X Y i j
  map_add' _ _ := by simp [back, mul_add, sum_add_distrib]
  map_smul' _ _ := by simp [back, mul_left_comm, Finset.mul_sum]

def backR (X : Table I) (i j : I) : Table I →ₗ[ℝ] ℝ where
  toFun Y := back X Y i j
  map_add' _ _ := by simp [back, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [back, mul_assoc, Finset.mul_sum]

theorem weight_trace (U : A → Table I) :
    trace (rowGram U) = ∑ x, ∑ y, ∑ a, U a x y ^ 2 := by
  unfold trace rowGram
  simp only [pow_two]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem trace_drop (U : A → Table I) (q : A → ℝ) (unit : ∑ x, (q x)^2 = 1) :
    trace (rowGram (eraseDir U q)) + pair (mixture U q) (mixture U q) =
      trace (rowGram U) := by
  rw [weight_trace, weight_trace]
  simp only [pair, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← sq]
  exact linear_drop U q unit (coord x y)

end Growth.Sieve
