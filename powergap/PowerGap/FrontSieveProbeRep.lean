/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbePrice
public import PowerGap.FrontSievePhaseCount

/-! The tensor-square representation and its real matrix coefficients. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {X Y : Matrix I I ℝ} {u : I → ℝ}

variable {M L : Table I}

def rev (M : Table I) : Table I := fun i j => M j i

structure Frame (M : Table I) : Prop where
  rows : Orthogonal M
  cols : Orthogonal (rev M)

def rep (M : Table I) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun x y => M x.1 y.1 * M x.2 y.2

def vec (M : Table I) (x : I × I) := M x.1 x.2

omit [Fintype I] [DecidableEq I] in
theorem rep_transpose (M : Table I) : (rep M)ᵀ = rep (rev M) := rfl

theorem rep_rows (h : Orthogonal M) : rep M * (rep M)ᵀ = 1 := by
  ext ⟨x,y⟩ ⟨z,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  change (∑ i, ∑ j, (M x i*M y j)*(M z i*M w j)) = _
  have e : (∑ i, ∑ j, (M x i*M y j)*(M z i*M w j)) =
      (∑ i, M x i*M z i)*(∑ j, M y j*M w j) := by
    rw [expand_dot]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [e,h x z,h y w]
  by_cases a : x = z <;> by_cases b : y = w <;> simp [a,b]

theorem Frame.action (p : Frame M) : IsRot (rep M) := by
  refine ⟨rep_rows p.rows,?_⟩
  exact rep_rows p.cols

theorem unit_row (p : Orthogonal M) (i j : I) :
    rowGram (fun _ : Unit => M) i j = if i = j then 1 else 0 := by
  simpa [rowGram] using p i j

theorem vec_norm (p : Orthogonal M) : vec M ⬝ᵥ vec M = Fintype.card I := by
  simp [dotProduct,Fintype.sum_prod_type,vec,fun i => p i i]

theorem front_norm (p : Orthogonal M) (q : Orthogonal L) :
    (∑ i, ∑ j, (front M L i j)^2) = Fintype.card I := by
  have z := row_pair (fun _ : Unit => M) (fun _ : Unit => L)
  simpa [pair,unit_row p,unit_row q] using z.symm

theorem back_norm (p : Frame M) (q : Frame L) :
    (∑ i, ∑ j, (back M L i j)^2) = Fintype.card I :=
  front_norm q.cols p.cols

omit [DecidableEq I] in
theorem cross_rep (M L : Table I) :
    ∑ i, ∑ j, front M L i j * back M L i j =
      vec L ⬝ᵥ (rep M *ᵥ vec L) := by
  have s (f : I → I → I → I → ℝ) :
      (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ j, ∑ i, ∑ y, f i j x y := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun x j => ∑ i, ∑ y, f i j x y)]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [front,back,expand_dot]
  rw [s]
  change _ = ∑ p : I × I, vec L p * (∑ q : I × I, rep M p q * vec L q)
  simp only [Fintype.sum_prod_type,Finset.mul_sum,vec,rep,Matrix.of_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  ring

end Sample
end Growth.Sieve
