/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceShift
public import PowerGap.SliceSmoothCost

/-! A common almost invariant subspace on which small words act nearly as scalars. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

theorem Design.slice_common (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 4578015 ≤ 2*e) (step : j ≤ t^852650)
    {r : ℕ} (rr : r ≤ 32)
    (words : D ⊆ ((relatives S R)^orbitLength t q j)^r) (sub : F ⊆ D)
    (limit : ∀ V ∈ F, ‖offset V‖*(power t 18000000)^4 ≤ 1) :
    ∃ P : Submodule ℝ E, ScalarPlane D F J P (finrank ℝ Q) (tower t 844180)⁻¹ := by
  let := Ready.nontrivial p
  obtain ⟨a,b,c,u,v⟩ := slice_smoothing_charge big p.dim
  have rk := forbidden_rank J K Q
  have m := (d.slice_data scale p).dim
  refine scalar_plane (Q:=forbidden J K Q) p.units (by omega) (by omega)
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) a ?_ ?_ b
    (inv_pos.mpr (tower_pos _ _)) (inv_le_one_of_one_le₀ (tower_one _ _)) c u v
  · intro k _ U hu
    exact slice_central p.left words hu
  intro k km U hu V hv
  have w := slice_conj_charge (D:=(relatives S R)^orbitLength t q j) (F:=D)
    (r:=r) (m:=2^(t^844195)) (U:=U) (V:=V) (L:=k) (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) words km hu (sub hv)
  have t' := (mul_le_mul_of_nonneg_right (slice_offset_shift U V)
    (pow_nonneg (power_pos big _).le 4)).trans (limit V hv)
  have size := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2^(t^844195)+2^(t^844195)+1) rr) (4*t^852710)) 2)
  exact d.slice_word scale p high step (size.trans (slice_span_bound big)) w t'

end Sketch
end BGT.Gap.Power.Rotations
