/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcRestart
public import PowerGap.ArcPath
public import PowerGap.GapConflict
public import PowerGap.FirstAscent

/-! The filtered charge covers all doublings on the coarse mesh. -/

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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.observed_gap_ascent {s : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (o : ArcOrbit (relatives s₀ R) t q j (forbidden J K Q) b c) (step : j ≤ n)
    (res : WindowReserve (relatives s₀ R) t q j s)
    (lo : 50 < b₀) (top : b₀ ≤ 623116)
    (sharp : 2*gapIndex b₀ ≤ min 510016 (max 2016 (min e 3000001-2234500+16)))
    (fit : (gapIndex b₀-3)+8 < 311577)
    (none : GapAt t e (gapIndex b₀) ((relatives s₀ R)^gapSpan t q n) J)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^(gapCharge (gapIndex b₀)+s)))*b.card)
    (hi : ∀ V ∈ b, invPower t b₀ ≤ tau (op V)) : False := by
  let := Ready.nontrivial p
  let P := forbidden J K Q
  have fit' := gap_index_fits lo top
  have rank := Ready.gap_rank scale p fit'.2.1 none
  have hv : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have sz : dR Q ≤ power t (Rotations.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have q : (Rotations.splitAt e)+(b₀+4) < e := by
    have th := gap_threshold_room rank fit'.1 sharp
    unfold gapIndex at th
    omega
  have rP : dR P ≤ 4*dR Q := by unfold dR; exact_mod_cast forbidden_rank J K Q
  have pp : exceptionalRatio P ≤ invPower t (b₀+4) := by
    refine le_trans ?_ (score_precision_at q big hv sz)
    exact mul_le_mul_of_nonneg_right (by linarith only [rP,dR_nonneg Q]) (inv_nonneg.mpr (dR_nonneg E))
  have avg : invPower t b₀ ≤ |tau (rotMean b)| := by
    rw [← mean_trace]
    exact (le_expect (o.nonempty (Ready.has_one p)) hi).trans (le_abs_self _)
  obtain ⟨f,r,v,cost,z⟩ := arc_finish (r := gapGain b₀) (ℓ := gapIndex b₀) p d
    (P := P) rfl o price (by omega) pp (by omega) avg (by unfold gapGain; omega)
  have dp : 0 < finrank ℝ E := finrank_pos
  have h := observed_restart fit p o res r v cost (observed_gap_cost s big dp lo top le_rfl)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ gapIndex b₀)])
  exact gap_conflict big rank sharp (Ready.has_one p) step fit'.1 none h

end Sketch
end BGT.Gap.Power.Rotations
