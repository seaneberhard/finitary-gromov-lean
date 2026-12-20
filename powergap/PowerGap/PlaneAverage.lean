/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestrictedTrace

/-! Conjugating by the same short law transfers the average trace bias to an arbitrary weak input block of sufficient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

theorem plane_loss (big : 6000001 ≤ t) {d r : ℝ} (d₀ : power t 293598 ≤ d)
    (r₀ : r ≤ power t 232900) :
    64*(r+1) ≤ d*(invPower t 6425/4) := by
  have g : 512*power t 232900*power t 6425 ≤ d := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by decide) (by norm_num)).trans d₀
  rw [invPower,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 4),← div_eq_mul_inv,
    le_div_iff₀ (power_pos big _)]
  linarith only [g,mul_le_mul_of_nonneg_right r₀ (power_pos big 6425).le,
    mul_le_mul_of_nonneg_right (power_one big 232900) (power_pos big 6425).le]

theorem mean_part [Nontrivial E] [Nontrivial F] (a : Law E)
    (w : |a.mean (fun U => tau (op V*spun (plane L) U)) -
      tau (op V) * tau (plane L)| ≤ 64*(dR Q+1)*(dR E)⁻¹)
    (error : 64*(dR Q+1) ≤ dR F*(ε/4)) (v : ε ≤ tau (op V)) :
    3*ε/4 ≤ a.mean (fun U => partTrace L (turn V U⁻¹)) := by
  simp only [scaled_part L] at w
  rw [expect_scale,tau_eq (plane L),plane_trace] at w
  have p : 0 < dR F*(dR E)⁻¹ := mul_pos dR_pos (inv_pos.mpr dR_pos)
  apply le_of_mul_le_mul_left _ p
  linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left v p.le,
    mul_le_mul_of_nonneg_right error (inv_pos.mpr (dR_pos (E := E))).le]

variable [DecidableEq (Rot E)]

/-- Independent input for the supplementary Gaussian proof. -/
structure PlaneTest (law : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (t q : ℕ) : Prop where
  nontrivial : Nontrivial E
  rank : finrank ℝ Q ≤ t^232900
  one : 1 ∈ D
  short : ∀ x ∈ law.atoms, x.2 ∈ D^(2*q)
  linear : ∀ {Z B : E →L[ℝ] E}, ‖Z‖ ≤ 1 → adjoint Z = Z → ‖B‖ ≤ 1 →
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹

omit [Finite I] in
theorem PlaneTest.part (big : 6000001 ≤ t) (d : PlaneTest law (relatives s₀ R) Q t q)
    (dim : t^293598 ≤ finrank ℝ F) (v : invPower t 6425 ≤ tau (op V)) :
    3*invPower t 6425/4 ≤ law.mean (fun U => partTrace L (turn V U⁻¹)) := by
  let := d.nontrivial
  let : Nontrivial F := finrank_pos_iff.mp
    ((pow_pos (by omega : 0 < t) _).trans_le dim)
  have a : power t 293598 ≤ dR F := by unfold dR power; exact_mod_cast dim
  have b : dR Q ≤ power t 232900 := Nat.cast_le.mpr d.rank
  exact mean_part L law (d.linear (plane_small L) (plane_adj L) (norm_op V))
    (plane_loss big a b) v

end Sketch
end BGT.Gap.Power.Rotations
