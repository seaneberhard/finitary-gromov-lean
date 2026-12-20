/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FractionalExchange
public import PowerGap.TightRound

/-! A dyadic dimension d ≤ t^D, log horizon t^H and log packing bound t^(D+E) give the exact growth power 1+D/E when H ≤ E ≤ D ≤ 2E. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

namespace Fractional

open Rotations

set_option exponentiation.threshold 25000000

variable {D E H T N M : ℕ} {u : ℝ}

theorem scale (h : 100 ≤ M) (hu : 0 ≤ u) (le : u ≤ 2) (i : ℕ) :
    Scale (baseAt M (i+1)) (level M (i+1)) (weight u (i+1)) (4*baseAt M i^5022) := by
  apply build_room (level_high i h) rfl (level_step M i) rfl (positive hu _)
  exact (bound le _).trans ((Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) 2).trans
    (Nat.pow_le_pow_right (by have := level_high (i+1) h; omega : 0 < level M (i+1))
      (by decide : 2 ≤ 3)))

theorem levels (ep : 0 < E) (le : E ≤ D) (cap : D ≤ 2*E) (length : H ≤ E)
    (big : 2*D+1 ≤ T) (startN : T^D ≤ N) (hn : 2000000000 ≤ N)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^H)) (t^D) (2^(t^(D+E)))) :
    Levels (4*N^2) ((D:ℝ)/E) := by
  have highM : 100 ≤ 4*N^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) N; omega
  have hu : 0 ≤ (D:ℝ)/E := by positivity
  have lim : (D:ℝ)/E ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast cap)
  intro i
  induction i with
  | zero =>
    rw [start]
    exact unit_criterion (by unfold baseAt; positivity)
  | succ i ih =>
    have b : baseAt (4*N^2) i ≤ baseAt (4*N^2) (i+1) := by
      unfold baseAt
      rw [level_step]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have sc := scale highM hu lim i
    intro G _ _ S s vol
    refine sc.induction_step b (sc.from_rotations (p := baseAt (4*N^2) i)
      (by unfold baseAt; positivity) b (le_of_eq (by ring)) (dim hu lim i hn)
      (tight ep le length big startN (by omega) packing (positive hu i) (power ep D i))) ih S s vol

universe u₀

theorem Levels.certificate (h : Levels M u) (highM : 100 ≤ M)
    (hu : 0 ≤ u) (le : u ≤ 2) :
    Certificate.{u₀} (1+u) (coefficient M (1+u)) where
  positive := coefficient_pos highM _
  series := by
    intro G _ A top R big sz
    have a := (h.common highM hu big).series A top
      ((log_le_iff_le_exp (ball_pos A R)).mp sz)
    simpa only [ball,tenth,Nat.floor_natCast] using a
  growth := by
    intro G _ A top nv R big
    apply (lt_log_iff_exp_lt (ball_pos A R)).mpr
    rcases le_total (log R) (10^6*(M:ℝ)) with lo|hi
    · exact ((low_volume highM (by linarith : 1 ≤ 1+u) big lo).trans (tenth_le big)).trans_lt (ball_linear A top nv)
    obtain ⟨low,room⟩ := power_room_real highM (by linarith : 1 ≤ 1+u) (by linarith) big hi
    exact lt_of_not_ge (fun c => nv
      ((h.common highM hu big).virtual A top c low room))
  simple := by
    intro G _ _ _ A top na R big endpt
    rcases eq_or_lt_of_le big with eq|lt
    · subst R
      rw [log_one,zero_rpow (by linarith : 1+u ≠ 0),mul_zero]
      exact log_pos ((by norm_num : (1:ℝ) < 2).trans_le (ball_two top le_rfl))
    exact (h.common highM hu big).through_diameter A top na lt endpt

end Fractional

end BGT.Gap.Power
