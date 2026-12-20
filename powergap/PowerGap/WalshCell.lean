/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshCost
public import PowerGap.StableTagged
public import PowerGap.StableSquare
public import PowerGap.WalshMean

/-! Fix the action on a repeated table by recording one common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem walsh_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^1164730)
    {samples : ℕ} (ys : samples ≤ 3000001) (fee : Fintype.card I*t^samples ≤ t^1899939)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) {R : Submodule ℝ E}
    (bad : ∀ x ∉ z, b x ∈ R) (rankR : (finrank ℝ R)^2 ≤ finrank ℝ E*t^1899939)
    (stable : Fixed (relatives s U) id R.starProjection (blockTrack t i h*tower t 1164975))
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 1164960))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool))) :
    ∀ {q : ℕ}, (2*(q:ℝ)+1)*(blockTrack t i h*tower t 1164975) ≤ (tower t 1164750)⁻¹ →
    ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^1899968)*price z U ((weak big).ρ 0) ∧
      ∀ x ∈ z, ∀ y ∈ z,
        ‖(op (U x*W) - op (U y*W))*mat (sampled (taggedRows f u) v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^samples) := ⟨by positivity⟩
  intro q bound W hw r inc ne
  obtain ⟨z,sub,n,keep,fix⟩ := freeze_tagged_stable big ne inc hw b u tag bad stable bound ((weak big).ρ 0)
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact stable_charge big fee rankR
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨inc (sub hy),inc (sub hx)⟩,rfl⟩
  have d : Fintype.card D ≤ t^3000001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^3000001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^samples)) ≤ t^3000001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp ys
  have all := walsh_card _ _ d sz
  have ds : Fintype.card D ≤ t^3000001 * (2*t^3000001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have act := test_shift test m hw
  rw [show W⁻¹*((U y)⁻¹*U x)*W = (U y*W)⁻¹*(U x*W) by
    rw [mul_inv_rev]; simp only [mul_assoc]] at act
  have ep := mul_pos (turn_positive big i h) (tower_pos t 1164960)
  have p := padded_motion b (by positivity) act (fix y hy x hx) (walsh_cost big ds d) (walsh_cost big all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  have bd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 1164960 ≤ 1164975)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bound
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 1164740) (by decide)
    bd (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations
