/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseBudget
public import PowerGap.PulseLength
public import PowerGap.StableRadii

/-! No pair can violate the column estimate, even after allowing every commutator step. -/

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

theorem reserveLevel (p : Ready big i h S R J K) (scale : BlockScale t (finrank ℝ E) e) :
    1875299 ≤ e := by
  rw [← scale.log_eq]
  exact Nat.le_log_of_pow_le (by omega) p.reserve

theorem Design.pulse_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^766580) :
    SmallPacking ((relatives S R)^(3*(16^(t^765915+1)*(2*orbitLength t q j))))
      (digitRank t e) (digitBase t e) (tower t 766744)⁻¹ := by
  intro F u f
  rw [← pow_mul] at u
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big (reserveLevel p scale) scale.hi d.length step) F u ?_)
    (digit_overflow big scale.lo scale.hi)
  intro V v W w ne
  exact (pulse_width big (reserveLevel p scale) scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)

theorem Design.pulse_data (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    PulseData law t Q J K (tower t 12) := by
  have g : 4 ≤ momentOrder t (finrank ℝ E) :=
    (show 4 ≤ t by omega).trans ((le_self_pow₀ (by omega) (by decide : 65 ≠ 0)).trans
      (moment_order_base big _))
  exact ⟨p.units,d.moments,g,pulse_room big scale d.rank,
    tower_up big _ (by decide) (by norm_num),pulse_large big p.dim⟩

theorem Design.pulse_pairs (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^766580)
    (u : U ∈ (relatives S R)^orbitLength t q j)
    (v : V ∈ (relatives S R)^orbitLength t q j)
    (low : fixedFine t < separation U V) (near : separation U V ≤ 2*fixedR t) :
    GoodColumns J K Q (offset (U⁻¹*V)) ((tower t 4)⁻¹ * ‖offset (U⁻¹*V)‖) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 3000001 := Nat.cast_le.mpr p.dim
  have rr := fixed_columns big (dR_nonneg E) ed
  have x : ‖offset (U⁻¹*V)‖ = ‖op U-op V‖ := by rw [relative_norm,norm_sub_rev]
  have w := (fixed_width big).trans (low.le.trans (separation_le _ _))
  have g := (op_le_separation U V).trans
    ((mul_le_mul_of_nonneg_left near (sqrt_nonneg _)).trans rr.1)
  rw [← x] at w g
  obtain ⟨sm,fit⟩ := fixed_pairs big g
  refine (d.pulse_data scale p).control (pulse_cut big (reserveLevel p scale) scale d.rank p.dim) (Ready.has_one p)
    (relatives_inv S R) (d.pulse_cap scale p step) ?_ ?_ w sm fit
    (inv_nonneg.mpr (tower_pos _ _).le)
  · intro z hz
    have m := orbit_poly big q j 0 (by decide)
    rw [pow_zero,one_mul] at m
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hz)
  rw [two_mul,pow_add]
  exact mul_mem_mul (word_inv (relatives_inv _ _) u) v

end Sketch
end BGT.Gap.Power.Rotations
