/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DigitPacking

/-! The coarse radius pays for centralizers only once. The much finer record has dimension at most the ambient dimension times eight exceptional ranks plus four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

def coarse (t e j : ℕ) := max (resolution t j) (tower t ((535200-2*e)+30))⁻¹

theorem coarse_pos (t e j : ℕ) : 0 < coarse t e j :=
  (inv_pos.mpr (tower_pos t ((535200-2*e)+30))).trans_le (le_max_right _ _)

theorem coarse_fit (big : 600001 ≤ t) (_v : e ≤ 300000) (j : ℕ) :
    1+coarse t e j/8 ≤ 2^(t^((535200-2*e)+31))*(coarse t e j/8) := by
  have a : 9*tower t ((535200-2*e)+30) ≤ tower t ((535200-2*e)+31) :=
    (mul_le_mul_of_nonneg_right
      ((by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big ((535200-2*e)+30) (by omega)))
      (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))
  have w : (9:ℝ) ≤ tower t ((535200-2*e)+31) * coarse t e j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact a
  have d : coarse t e j ≤ 1 := max_le (dyadic_small _ _)
    (inv_le_one_of_one_le₀ (tower_one _ _))
  unfold tower at w
  linarith only [d,w]

theorem fine_fit (big : 600001 ≤ t) :
    1+(tower t 87462)⁻¹ ≤ 2^(t^87463)*(tower t 87462)⁻¹ := by
  have a : (tower t 87462)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
  apply le_trans (by linarith only [a] : 1+(tower t 87462)⁻¹ ≤ 2)
  rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
  exact (mul_le_mul_of_nonneg_right
    ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 87462 (by decide)))
    (tower_pos _ _).le).trans (radix_product big (by decide : 87462 < 87463) (by decide))

theorem refinement_price (big : 600001 ≤ t) {k d : ℕ}
    (rk : k ≤ t^153000) :
    t^87463*((8*k+4)*d) ≤ d*t^240464 := by
  have a : 1 ≤ t^153000 := one_le_pow₀ (by omega)
  have p : 8*k+4 ≤ t^153001 := by
    rw [pow_succ' t 153000]
    exact (by omega : 8*k+4 ≤ 12*t^153000).trans (Nat.mul_le_mul_right _ (by omega))
  rw [← Nat.mul_assoc,Nat.mul_comm _ d]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ p).trans ?_)
  rw [← pow_add]

open Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {J K : E →L[ℝ] E}
  {Q : Submodule ℝ E} {law : Law E} {I : Type} [Finite I] {s₀ : Finset I}
  {R : I → Rot E} {big : 600001 ≤ t} {a : Finset (Rot E)}

theorem Design.coarse_net (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^87390)
    (v : Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a) :
    ∃ b ⊆ a, Apart b (coarse t e j) ∧ a.card ≤ 2^(finrank ℝ E*t^240464)*b.card := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300000 := Nat.cast_le.mpr p.dim
  obtain ⟨u,_,e,_⟩ := digit_relative big scale.hi (dR_nonneg E) ed
  have l := (tower_fraction big (by decide : 4 < 87462) (by decide : 87400 < 87462)
    (dimension_small big (dR_nonneg E) ed).1).trans (fine_floor big step)
  obtain ⟨b,sub,w,f⟩ := thin_net p.units v.apart (inv_pos.mpr (tower_pos t 87462))
    (fine_fit big) l (inv_nonneg.mpr (tower_pos _ _).le) u e
    (inv_nonneg.mpr (tower_pos _ _).le)
    (fun V u W w ne near => d.local_pairs scale p step (v.subset u) (v.subset w)
      (v.apart V u W w ne) near)
  exact ⟨b,sub,w,f.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (refinement_price big d.rank)))⟩

end Sketch
end BGT.Gap.Power.Rotations
