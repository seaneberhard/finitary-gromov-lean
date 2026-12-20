/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBlockMotion
public import PowerGap.LocalLevels

/-! Lengths, restrictions and displacement for arbitrary products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}


theorem closed_word (sub : ∀ X ∈ C, X ∈ H) (w : W ∈ C^m) : W ∈ H := by
  induction m generalizing W with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    exact w.symm ▸ H.one_mem
  | succ m ih =>
    rw [pow_succ] at w
    obtain ⟨A,x,B,y,rfl⟩ := mem_mul.mp w
    exact H.mul_mem (ih x) (sub _ y)

theorem Actions.word (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (each : ∀ X ∈ C, Motion P b X δ) (w : W ∈ C^m) : Motion P b W ((m:ℝ)*δ) := by
  induction m generalizing W with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    rw [w,Nat.cast_zero,zero_mul]
    exact act.zero le_rfl
  | succ m ih =>
    rw [pow_succ] at w
    obtain ⟨A,x,B,y,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul]
    exact act.sum (closed_word sub x) (sub _ y) (ih x) (each _ y)

def motionTest (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (k : ℕ) (W : Rot E) :=
  Motion P b W ((2:ℝ)^(2^k+1))⁻¹

theorem motion_next (k : ℕ) :
    2*((2:ℝ)^(2^k+1))⁻¹*((2:ℝ)^(2^k+1))⁻¹ = ((2:ℝ)^(2^(k+1)+1))⁻¹ := by
  rw [pow_succ (2:ℕ) k,mul_two,pow_succ,pow_add,pow_succ]
  field_simp
  rw [pow_add,sq]

theorem Actions.decay (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) :
    OrbitDecay C (motionTest P b) r h := by
  intro k _ U u V v X x a Y y d
  have s := sub _ u
  have t := sub _ v
  have g := closed_word sub x
  have l := closed_word sub y
  unfold motionTest at *
  rw [← motion_next k]
  exact act.quad (H.mul_mem (H.mul_mem s g) (H.inv_mem s))
    (H.mul_mem (H.mul_mem t l) (H.inv_mem t)) (act.invariant s g a) (act.invariant t l d)

end Sketch
end BGT.Gap.Power.Rotations
