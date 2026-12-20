/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StablePrice
public import PowerGap.StableRefine

/-! Produce an invariant exceptional space that captures all almost fixed rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t} [Finite I] [DecidableEq (Rot E)]

theorem stable_common (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 1164960)
        (tower t 1164870)⁻¹ Q ∧
      Fixed (relatives s F) id Q.starProjection (blockTrack t i h*tower t 1164965) := by
  have p := (block_δ big i).le.trans (block_base big i h)
  have w : (finrank ℝ E:ℝ)^2 * (((tower t 1164890)⁻¹)⁻¹*
      (((2^(t^1164880):ℕ):ℝ)*(blockTrack t i h*tower t 1164960))) ≤
      blockTrack t i h*tower t 1164965 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact stable_fee big a.dim (by decide) (by decide) (tower_pos t 1164880).le
      (tower_mono big (by decide))
  have b : CaptureBudget (relatives s F) id (t^(splitSize t (finrank ℝ E))) (2^(t^1164880))
      ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 1164960)
      (tower t 1164890)⁻¹ (tower t 1164870)⁻¹ := by
    refine ⟨rigid_rel a,capture_dim big a.rank,mul_nonneg p (tower_pos _ _).le,
      inv_pos.mpr (tower_pos _ _),w.trans ((mul_le_mul_of_nonneg_left
        (tower_mono big (by decide)) p).trans (stable_limit big a.stage)),
        inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
    all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
    · exact stable_small big a.dim
    · exact stable_large big a.dim
  obtain ⟨Q,rk,capt,fix⟩ := b.stable
  exact ⟨Q,rk,capt,fun U hu => (fix U hu).trans w⟩

theorem stable_cover (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 1164960)
        (tower t 1164840)⁻¹ Q ∧
      Fixed (relatives s F) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 1164975) := by
  obtain ⟨Q,rk,capt,fix⟩ := stable_common a
  have fee := stable_fee (i := i) (h := h) (m := 1164965) (n := 1164975) big a.dim
    (by decide) (by decide) (by norm_num : (0:ℝ) ≤ 4)
    (le_trans (by norm_num) (tower_big big _ (by decide)))
  obtain ⟨P,rP,eq,fixed,low⟩ := StableRefine a.units (fun _ hu => central_rel a.left hu)
    (fun _ hu => central_rel a.right hu) (rigid_rel a) (stable_dim big a.rank)
    rk fix (inv_pos.mpr (tower_pos _ _)) (fee.trans (stable_limit big a.stage))
  have u : 0+(finrank ℝ E:ℝ)*(tower t 1164890)⁻¹ ≤ ((tower t 1164870)⁻¹)^2 := by
    rw [zero_add]
    exact (le_mul_of_one_le_left (mul_nonneg (by positivity) (inv_pos.mpr (tower_pos _ _)).le)
      (tower_one t 1164880)).trans ((stable_small big a.dim).trans
        (div_le_self (sq_nonneg _) (by norm_num)))
  refine ⟨P,rP,fun R r v x hx n =>
    (capt.pull (inv_pos.mpr (tower_pos _ _)).le low u R r v x hx n).trans
      (stable_relax big),?_⟩
  rw [eq]
  exact fun U hu => (fixed U hu).trans fee

end Sketch
end BGT.Gap.Power.Rotations
