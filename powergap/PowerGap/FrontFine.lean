/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontJoint

/-! Coarse packing at length 8^j limits the logarithmic cost at radius 2/2^j by a factor j. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable [DecidableEq (Rot E)] {W : Finset (Rot E)}

def Bounded (W : Finset (Rot E)) (q H : ℕ) : Prop :=
  ∀ C ⊆ (symmetric W)^q, Packed C → C.card ≤ H

theorem Bounded.fine [Finite I] (h : Bounded W q H)
    (len : 8^j*k ≤ q) (mem : ∀ i ∈ s, B i ∈ (symmetric W)^k) :
    price s B (2/2^j) ≤ H^j := by
  classical
  induction j generalizing k B with
  | zero =>
    rw [pow_zero,div_one,pow_zero]
    exact crude _ _
  | succ j ih =>
    obtain ⟨C,sub,pac,cover⟩ := packed_reps (s.image B)
    have sub' : C ⊆ (symmetric W)^k := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hx)
      exact mem i hi
    have le : k ≤ q := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8^(j+1))).trans len
    have bound := h C (sub'.trans (pow_subset_pow_right (mem_insert_self _ _) le)) pac
    have pick (i) : ∃ X : Rot E, i ∈ s → X ∈ C ∧ ‖op (B i)-op X‖ ≤ 1/2000 := by
      by_cases hi : i ∈ s
      · obtain ⟨x,hx,b⟩ := cover _ (mem_image_of_mem B hi)
        exact ⟨x,fun _ => ⟨hx,b⟩⟩
      exact ⟨1,fun hi' => (hi hi').elim⟩
    choose D c using pick
    let T i := boost (D i) (B i)
    have l : 8^j*(8*k) ≤ q := by rwa [← mul_assoc,← pow_succ]
    have n := ih (B:=T) l (fun i hi => boost_mem (mem i hi) (sub' (c i hi).1))
    rw [pow_succ' H]
    refine le_trans (merged D T (fun i hi => (c i hi).1) ?_) (Nat.mul_le_mul bound n)
    intro i hi x hx e close
    have a := (c i hi).2
    unfold T at close
    rw [e] at a close
    have fit := (expand a (c x hx).2).trans close
    rw [show (2:ℝ)/2^(j+1) = (2/2^j)/2 by rw [pow_succ];ring]
    linarith only [fit]

end Front
end BGT.Gap.Power.Rotations
