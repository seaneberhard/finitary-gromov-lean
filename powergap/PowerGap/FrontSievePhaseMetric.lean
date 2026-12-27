/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceSieve
public import Mathlib.Tactic.Group

/-! Depth of an expression in differences and commutators. Persistence of a test. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

def bracket (x y : G) := x*y*x⁻¹*y⁻¹

inductive Born (A : Finset G) : ℕ → G → Prop
  | start {x : G} (hx : x ∈ A) : Born A 0 x
  | stay {n : ℕ} {x : G} (hx : Born A n x) : Born A (n+1) x
  | diff {n : ℕ} {x y : G} (hx : Born A n x) (hy : Born A n y) : Born A (n+1) (x⁻¹*y)
  | comm {n : ℕ} {x y : G} (hx : Born A n x) (hy : Born A n y) : Born A (n+1) (bracket x y)

def Reach (A : Finset G) (n : ℕ) (U : Finset G) := ∀ x ∈ U, Born A n x

theorem Born.grow (v : Born A k x) (e : k ≤ h) : Born A h x := by
  induction e with
  | refl => exact v
  | step _ ih => exact ih.stay

theorem Born.compose (v : Born A k x) (u : Reach S h A) : Born S (h+k) x := by
  induction v with
  | start hx => exact u _ hx
  | stay _ i => exact i.stay
  | diff _ _ i j => exact i.diff j
  | comm _ _ i j => exact i.comm j

theorem Reach.id (A : Finset G) : Reach A 0 A := fun _ hx => Born.start hx
theorem Reach.mono (v : Reach A k U) (e : k ≤ h) : Reach A h U :=
  fun _ hx => (v _ hx).grow e
theorem Reach.sub (v : Reach A k U) (s : V ⊆ U) : Reach A k V :=
  fun _ hx => v _ (s hx)
theorem Reach.thenDo (u : Reach S h A) (v : Reach A k U) : Reach S (h+k) U :=
  fun _ hx => (v _ hx).compose u

/-- A bi-invariant pseudometric on the group. -/
structure Gauge (G : Type) [Group G] where
  d : G → G → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ p x y, d (p*x) (p*y) = d x y
  right : ∀ p x y, d (x*p) (y*p) = d x y

namespace Gauge
variable (D : Gauge G)

theorem nonneg (x y : G) : 0 ≤ D.d x y := by
  have a := D.triangle x y x
  rw [D.self,D.symm y x] at a
  linarith only [a]

def err (p x : G) := D.d (p*x) (x*p)

theorem add_err (p x y : G) : D.err p (x*y) ≤ D.err p x + D.err p y := by
  refine (D.triangle _ (x*p*y) _).trans ?_
  rw [← mul_assoc p, D.right, mul_assoc x p, mul_assoc x y, D.left]
  exact le_rfl

theorem inv_err (p x : G) : D.err p x⁻¹ = D.err p x := by
  rw [err,← D.left x,← D.right x,D.symm,err]
  congr 1 <;> group

theorem diff_err (p x y : G) : D.err p (x⁻¹*y) ≤ D.err p x + D.err p y := by
  simpa only [D.inv_err] using D.add_err p x⁻¹ y

theorem bracket_err (p x y : G) :
    D.err p (bracket x y) ≤ 2*D.err p x + 2*D.err p y := by
  unfold bracket
  have i := D.add_err p (x*y*x⁻¹) y⁻¹
  have j := D.add_err p (x*y) x⁻¹
  rw [D.inv_err] at i j
  linarith only [i,j,D.add_err p x y]

theorem records (x y p : G) :
    D.err p (x⁻¹*y) = D.d (bracket x p) (bracket y p) := by
  rw [err,← D.left x,← D.right y⁻¹,← D.right p⁻¹]
  unfold bracket
  congr 1 <;> group

theorem persists (p : G) (v : Born A h x) (pos : 0 ≤ η)
    (ok : ∀ y ∈ A, D.err p y ≤ η) : D.err p x ≤ 4^h * η := by
  induction v with
  | start hx => simpa using ok _ hx
  | @stay n _ _ ih =>
    rw [pow_succ]
    exact ih.trans (by linarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) pos])
  | @diff n _ _ _ _ i j =>
    rw [pow_succ]
    refine (D.diff_err _ _ _).trans ?_
    linarith only [i,j,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) pos]
  | comm _ _ i j =>
    rw [pow_succ]
    refine (D.bracket_err _ _ _).trans ?_
    linarith only [i,j]

end Gauge
end Phases
end Growth.Sieve
