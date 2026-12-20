/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JoinedSample
public import PowerGap.JointSample

/-! Use the ordinary unprojected test at degree one and the rank-independent estimate on the long rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]

theorem sample_floor {n : ℕ} (big : 6000001 ≤ t) (rk : t^1899996 ≤ n) :
    power t (2*powerLength t n+40) ≤ (n:ℝ) := by
  have nh := Nat.le_log_of_pow_le (by omega : 1 < t) rk
  have ne : n ≠ 0 := ((pow_pos (by omega : 0 < t) _).trans_le rk).ne'
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t ne))
  unfold powerLength
  omega

theorem shielded_joint (big : 6000001 ≤ t) {τ : ℕ}
    (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (dim : finrank ℝ E ≤ t^3000001) (rk : t^1899996 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    {P : E →L[ℝ] E} (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ∃ u ∈ law.atoms,
      GoodTrace 1 (power t τ)⁻¹ (units4 J K) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) Z X u.2⁻¹ := by
  have rs := splitSize_lo t (finrank ℝ E)
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  let n := powerLength t (finrank ℝ E)
  have ord : power t (2*n+40) ≤ dR E := sample_floor big rk
  have fit : power t (2*n+20) ≤ dR E := (power_mono big (by omega)).trans ord
  have d : power t (((splitSize t (finrank ℝ E))+10)+τ) ≤ dR E := Nat.cast_le.mpr ok
  have f := rank_allowance (s := ((splitSize t (finrank ℝ E))-9)-τ) big d c (dR_nonneg Q) (by omega)
  have low := rank_discount (s := 2*n+20) (j := 0) (r := 0) big ord (power_pos big _).le le_rfl (by omega)
  have l : 10*t^0+17 ≤ momentOrder t (finrank ℝ E) := by
    rw [pow_zero]
    exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _))
  have first := relaxed_errors (l := τ) big dim a rev s x z l d f (by omega)
  have all := joined_scaled (l := 2) big dim a rev s p x z (test_orders big (finrank ℝ E)) ord fit low (by unfold n; omega)
  obtain ⟨u,hu,k,m⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) first all
  exact ⟨u,hu,by simpa only [pow_zero] using (read_errors big k).1,read_errors big m⟩

end Sketch
end BGT.Gap.Power.Rotations
