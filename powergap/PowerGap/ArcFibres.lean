/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcOrbit
public import PowerGap.ArcWindow

/-! Translated conjugators retain the thin-family property. This estimate applies both to the weighted opening and to ordinary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

variable {z : ℕ}

theorem Ready.mesh_count (p : Ready big i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (fit : ((Rotations.splitAt e)+25)+l+l < e) (zlo : 54 ≤ z) (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (w : W ∈ (relatives S R)^orbitLength t q j)
    (m : Mesh J ((relatives S R)^orbitLength t q j) a₀)
    (o : Mesh J (a₀.image (turn W)) b₀)
    (bound : ∀ B : Finset a₀, ∀ F : a₀ → Rot E,
      SafeFamily t ((relatives S R)^gapSpan t q n) J B F →
      ThinFamily B F J →
      (∀ V ∈ B, ‖adAverage W L (point (F V)) - point (F V)‖ ≤ invPower t l) →
      B.card ≤ 2^(finrank ℝ E*t^z)) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z+1))*b₀.card := by
  let := Ready.nontrivial p
  have u := g.control big p.units (Ready.arc_access p q room) b fit
  have one := Ready.has_one p
  have sym := relatives_inv S R
  have a := m.thin u (fun _ x _ y => arc_diff big one sym (by omega) (m.subset x) (m.subset y))
  have s : (tower t 40)⁻¹ ≤ 1 := (inv_le_one₀ (tower_pos _ _)).mpr (tower_one _ _)
  refine le_trans (u.orbit (N := 2^(finrank ℝ E*t^z)) s pos len o
    (fun _ x _ y _ r => arc_power_twist big one sym (m.subset x) (m.subset y) w
      (r.trans_le (len.trans p.dim))) ?_) ?_
  · intro U _ B v
    refine bound B (fun V => U⁻¹*V.val) ?_ ?_ v
    · intro X _ Y _
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
      exact Ready.gap_orbit p room (m.subset X.property) (m.subset Y.property)
    intro X _ Y _ n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
    exact a _ X.property _ Y.property (fun e => n (Subtype.ext e))
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h := arc_price big (show 54 ≤ z+1 by omega) (finrank_pos (R := ℝ) (M := E))
  rw [Nat.add_sub_cancel] at h
  exact (Nat.add_le_add_left h _).trans (by
    rw [← two_mul,← mul_left_comm (finrank ℝ E),pow_succ' t z]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
