/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceList
public import Mathlib.Data.Fintype.BigOperators

/-! Coordinate proof of near-orthogonality for two covariance tails. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [Fintype K]

theorem cross_sum (f : J → K → A → I → B → I → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ i, ∑ b, ∑ j, f x y a i b j) =
     ∑ a, ∑ i, ∑ b, ∑ j, ∑ x, ∑ y, f x y a i b j := by
  let g := fun p : J × K => fun q : A × I × B × I =>
    f p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2
  simpa only [g, Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := g))

theorem expand_pair (f : A → I → ℝ) (g : B → I → ℝ) :
    (∑ a, ∑ i, f a i) * (∑ b, ∑ j, g b j) =
    ∑ a, ∑ i, ∑ b, ∑ j, f a i * g b j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem expand_dot (f : A → ℝ) (g : B → ℝ) :
    (∑ i, f i)*(∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

def rowGram (U : A → Table I) : Table I :=
  fun x y => ∑ a, ∑ i, U a x i * U a y i

def cov (U : A → Table I) (x i y j : I) : ℝ :=
  ∑ a, U a x i * U a y j

def purity (U : A → Table I) : ℝ :=
  ∑ x, ∑ y, ∑ i, ∑ j, (cov U x i j y)^2

def front (X Y : Table I) (i j : I) : ℝ := ∑ x, X x i * Y x j

def back (X Y : Table I) (i j : I) : ℝ := ∑ y, Y i y * X j y

def cross (U : A → Table I) (V : B → Table I) : ℝ :=
  ∑ a, ∑ i, ∑ b, ∑ j, front (U a) (V b) i j * back (U a) (V b) i j

def error (U : A → Table I) (V : B → Table I) : ℝ :=
  ∑ a, ∑ i, ∑ b, ∑ j, (front (U a) (V b) i j - back (U a) (V b) i j)^2

theorem row_pair (U : A → Table I) (V : B → Table I) :
    pair (rowGram U) (rowGram V) =
      ∑ a, ∑ i, ∑ b, ∑ j, (front (U a) (V b) i j)^2 := by
  unfold rowGram pair front
  simp only [expand_pair]
  simp only [pow_two, expand_dot]
  rw [cross_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem cross_formula (U : A → Table I) (V : B → Table I) :
    cross U V = ∑ x, ∑ y, ∑ i, ∑ j, cov U x i j y * cov V x j i y := by
  unfold cross front back cov
  simp only [expand_dot]
  rw [← cross_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have swap (f : A → B → I → ℝ) :
      (∑ a, ∑ b, ∑ j, f a b j) = ∑ j, ∑ a, ∑ b, f a b j := by
    rw [Finset.sum_comm (f := fun j => fun a => ∑ b, f a b j)]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [swap]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

end Growth.Sieve
