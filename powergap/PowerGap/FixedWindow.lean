/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedFee

/-! First telescope at one scale. Pay for just one finer record at the selected longer length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


set_option exponentiation.threshold 25000000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

variable {w k : ℕ}

theorem fixed_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 1164925)⁻¹) (step : j ≤ t^1164650) :
    adjustedWidth t i h (orbitLength t q j) ≤ fixedR t := by
  have r : tower t 1164925 ≤ ((↑(2^(t^1899975):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 1164925 ≤ 1899975)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 39 ≤ 1164810))).trans (fixed_floor big _ (by omega)))


theorem Design.fixed_window (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : 4900004+1 ≤ e+k+w)
    (square : 2*(splitSize t (finrank ℝ E))+54 ≤ e+k) (low : 54 ≤ k) (_ww : w ≤ 1164650)
    (z : ℕ) (room : z+t^w ≤ t^1164650) :
    ∃ j, z ≤ j ∧ j < z+t^w ∧ ∃ a c : Finset (Rot E),
      Net ((relatives S R)^orbitLength t q j) (fixedR t) a ∧
      Net ((relatives S R)^(32*orbitLength t q j)) (fixedFine t) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  have u (j : ℕ) := rot_net ((relatives S R)^orbitLength t q j)
    (show 0 ≤ fixedR t from (dyadic_pos _ _).le)
  choose f hf using u
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have h : t^4900004 ≤ finrank ℝ E*t^(k-1)*t^w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale.lower))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have cost : (f (z+t^w)).card ≤ 2^(finrank ℝ E*t^(k-1)*t^w) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
    refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
    intro U x V y uv
    exact (fixed_margin big p.index p.stage d.error room).trans_lt
      (((hf _).apart U x V y uv).trans_le (separation_le U V))
  obtain ⟨m,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^w) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  obtain ⟨b,net⟩ := rot_net ((relatives S R)^orbitLength t q (z+m+1))
    (show 0 ≤ fixedFine t from (dyadic_pos _ _).le)
  refine ⟨z+m,by omega,by omega,f (z+m),b,hf _,by rw [← orbit_succ]; exact net,?_⟩
  rw [← add_assoc] at c
  refine (d.fine_compare scale p (by omega) (hf _) net).trans ?_
  apply (Nat.mul_le_mul_left _ c).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (square_step big d.rank scale.lower (by omega) low)

end Sketch
end BGT.Gap.Power.Rotations
