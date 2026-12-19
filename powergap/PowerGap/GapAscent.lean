/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapConflict
public import PowerGap.FirstAscent

/-! An ascent with a variable accuracy and a variable number of steps excludes a gap on this interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.gap_ascent (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (o : LargeOrbit (relatives s₀ R) t q j b c) (step : j ≤ n)
    (lo : 400 < b₀) (top : b₀ ≤ 54442)
    (band : b₀ ≤ 27016 ∨ 190750+2*b₀+300 < e) (fit : (gapIndex b₀-3)+8 < 35310)
    (none : GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q n) J)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge (gapIndex b₀))))*b.card)
    (hi : ∀ V ∈ b, invPower t b₀ ≤ tau (op V)) : False := by
  let := Ready.nontrivial p
  have start := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le hi
  rw [sq,invPower_mul] at start
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 600001).trans (power_big big 300000 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))
  have a : 40000*invPower t (b₀+b₀+300) ≤ invPower t (b₀+b₀)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have dp : 0 < finrank ℝ E := finrank_pos
  have fee (u : ℕ) (hu : u ≤ rounds t (gapGain b₀)) :=
    (gap_cost big dp lo top hu).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide : 218860 ≤ 218860)))
  have prec := gap_accuracy scale p d lo top band none
  obtain ⟨f,r,v,cost,_,z⟩ := score_path_at (n := rounds t (gapGain b₀)) p d
    (by omega) (by omega) prec o start
    (invPower_gain big (by omega) (by norm_num)) (invPower_pos big 100) le_rfl g price
    (fun _ x => (Nat.add_le_add_left (by omega : 1 ≤ 20*finrank ℝ E) _).trans (fee _ x))
    (invPower_pos big _).le l a
  have fit' := gap_index_fits lo top
  have h := new_start fit p d o r v cost (fee _ le_rfl)
    (odds_threshold big fit'.2.2.2 z)
  exact gap_conflict big (Ready.gap_rank scale p fit'.2.1 none)
    (Ready.has_one p) step fit'.1 none h

end Sketch
end BGT.Gap.Power.Rotations
