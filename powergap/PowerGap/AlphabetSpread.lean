/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean

/-! A normalized Hilbert–Schmidt packing from the entropy price by the near-scalar estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem close_bias [Nontrivial E] (J : E →L[ℝ] E) (X Y : Rot E)
    (h : separation X Y ≤ ε+ε) :
    1 - bias J (X⁻¹*Y) ≤ 2*ε^2 := by
  have y := pow_le_pow_left₀ (show 0 ≤ separation X Y from norm_nonneg _) h 2
  rw [separation,norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at y
  linarith only [y,real_le_bias J (X⁻¹*Y)]

theorem Ready.scaled_packing [DecidableEq (Rot E)] {u : ℕ} (dim : finrank ℝ E ≤ t^(1535989+u)) (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t u) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^1535995) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) := by
  let := Ready.nontrivial p
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3071994)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  obtain ⟨s,sub,ap,net⟩ := net_exists S (fun x => point (R x)) l.le
  refine ⟨s,sub,?_,ap⟩
  by_contra! small
  have f := net_to_cells S (fun x => point (R x)) le_rfl net
  obtain ⟨a,_,ha,z,w⟩ := select_data ne (add_nonneg l.le l.le) (f.trans small)
    (fun x => op (R x)) ((weak big).ρ 0)
  obtain ⟨x,hx⟩ := ha
  have g := near_scalar_price (u := u) big dim p.units (R x) (R := R) (a := a)
    (fun y hy => (close_bias J (R x) (R y) (w x hx y hy)).trans v)
  have r := (p.bits.trans z).trans (Nat.mul_le_mul_left _ g)
  rw [← pow_add] at r
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (scalar_price_loss big finrank_pos)).not_ge r

theorem Ready.letter_packing [DecidableEq (Rot E)] (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t 1464012) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^1535995) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) :=
  Ready.scaled_packing (u := 1464012) p.dim p l v

end Sketch
end BGT.Gap.Power.Rotations
