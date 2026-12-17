/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadMean

/-! Condition on identical unobserved coordinates, leaving just the row covariance on a chosen subset of slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

variable {X A B E : Type} [Fintype X] [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def front (e : X ≃ A × B) (p : X × X) := ((e p.1).1,(e p.2).1)

def same [DecidableEq B] (e : X ≃ A × B) (p : X × X) : ℝ :=
  diag (e p.1).2 (e p.2).2

def join (e : X ≃ A × B) (p : A × A) (z : B) :=
  (e.symm (p.1,z),e.symm (p.2,z))

omit [Fintype X] [Fintype A] [Fintype B] in
@[simp] theorem front_join (e : X ≃ A × B) (p : A × A) (z : B) :
    front e (join e p z) = p := by simp [front,join]

theorem sum_same [DecidableEq B] (e : X ≃ A × B) (f : X × X → ℝ) :
    ∑ p, same e p * f p = ∑ a : A × A, ∑ b, f (join e a b) := by
  let g := fun p : (A × A) × (B × B) =>
    diag p.2.1 p.2.2 * f (e.symm (p.1.1,p.2.1),e.symm (p.1.2,p.2.2))
  let t : X × X ≃ (A × A) × (B × B) :=
    (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm A B A B)
  have h (p) : same e p * f p = g (t p) := by
    change _ = diag (e p.1).2 (e p.2).2 *
      f (e.symm ((e p.1).1,(e p.1).2),e.symm ((e p.2).1,(e p.2).2))
    simp [same]
  rw [Fintype.sum_equiv t _ g h,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp [g,diag,join]

def part (e : X ≃ A × B) (v : X × X → E) (p : A × A) :=
  ∑ b, v (join e p b)

def restrictK [DecidableEq B] (e : X ≃ A × B) (K : A × A → A × A → ℝ)
    (p q : X × X) :=
  same e p * same e q * K (front e p) (front e q)

theorem contract_quad [DecidableEq B] (e : X ≃ A × B) (K : A × A → A × A → ℝ)
    (v : X × X → E) :
    quad (restrictK e K) v = quad K (part e v) := by
  simp only [quad,restrictK,mul_assoc]
  simp_rw [← mul_sum, sum_same e, front_join]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [part,sum_inner,inner_sum,mul_sum]
  rw [sum_comm]

def pairs (v : X → E) (p : X × X) := v p.1 ⊗ₜ[ℝ] v p.2

def purity (e : X ≃ A × B) (v : X → E) : ℝ :=
  ∑ a, ‖part e (pairs v) a‖^2

theorem purity_le (e : X ≃ A × B) (v : X → E) :
    purity e v ≤ (∑ x, ‖v x‖^2)^2 := by
  let r := fun a : A => ∑ b : B, ‖v (e.symm (a,b))‖^2
  have total : ∑ x, ‖v x‖^2 = ∑ a, r a := by
    rw [← Equiv.sum_comp e.symm (fun x => ‖v x‖^2),Fintype.sum_prod_type]
  unfold purity
  rw [total,sq (∑ a, r a),sum_mul_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  have q : ‖part e (pairs v) (a,c)‖ ≤
      ∑ b : B, ‖v (e.symm (a,b))‖ * ‖v (e.symm (c,b))‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [join,pairs,norm_tmul,le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans
    (sum_mul_sq_le_sq_mul_sq univ _ _)

end Sketch
end BGT.Gap.Power.Rotations
