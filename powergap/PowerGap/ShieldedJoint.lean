/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShieldedSample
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
set_option exponentiation.threshold 1200000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]

theorem shielded_joint (big : 600001 ≤ t)
    (dim : finrank ℝ E ≤ t^300000) (rk : t^264248 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^129100)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    {P : E →L[ℝ] E} (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ∃ u ∈ law.atoms,
      GoodTrace 1 (power t 37030)⁻¹ (units4 J K) X Z u.2 ∧
      GoodTrace (t^89676) (power t 2)⁻¹ (screen P (units4 J K)) X Z u.2 ∧
      GoodTrace (t^89676) (power t 2)⁻¹ (screen P (units4 J K)) Z X u.2⁻¹ := by
  have b : power t 264248 ≤ dR E := by unfold power dR; exact_mod_cast rk
  have c : dR Q ≤ power t 129100 := by unfold power dR; exact_mod_cast q
  have fit : (power t 96000)^2 ≤ dR E := by
    rw [sq,power_mul]
    exact (power_mono big (by decide)).trans b
  have f := rank_discount (s := 0) big b c (dR_nonneg Q) (by decide)
  have low := rank_discount (s := 96000) (j := 0) (r := 0) big b (power_pos big _).le le_rfl (by decide)
  have tiny : (power t 0)^2 ≤ dR E := by
    rw [sq,power_mul]
    exact (power_mono big (by decide)).trans b
  have l : 10*t^0+17 ≤ t^89696 := by
    rw [pow_zero]
    exact le_trans (by omega : 10*1+17 ≤ t) (Nat.le_self_pow (by decide) _)
  have first := scaledErrors_mean (l := 37030) big dim a rev s x z l b tiny f (by decide)
  have all := shielded_scaled (l := 2) big dim a rev s p x z (test_orders big) b fit low (by decide)
  obtain ⟨u,hu,k,m⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) first all
  exact ⟨u,hu,by simpa only [pow_zero] using (read_errors big k).1,read_errors big m⟩

end Sketch
end BGT.Gap.Power.Rotations
