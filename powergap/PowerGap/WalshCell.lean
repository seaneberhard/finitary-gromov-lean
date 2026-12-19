/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshCost
public import PowerGap.WalshFreeze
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

set_option exponentiation.threshold 1200000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 600001 ≤ t}

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem walsh_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^113920)
    {samples : ℕ} (ys : samples ≤ 300000) (fee : Fintype.card I*t^samples ≤ t^215340)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) (extra : zᶜ.card ≤ t^215340)
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (scalarTrack t i h*tower t 114150))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool))) :
    ∀ {q : ℕ}, (2*(q:ℝ)+1)*(scalarTrack t i h*tower t 114150) ≤ (tower t 113940)⁻¹ →
    ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^215369)*price z U ((weak big).ρ 0) ∧
      ∀ x ∈ z, ∀ y ∈ z,
        ‖(op (U x*W) - op (U y*W))*mat (sampled (taggedRows f u) v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^samples) := ⟨by positivity⟩
  intro q bound W hw r inc ne
  obtain ⟨z,sub,n,keep,fix⟩ := freeze_tagged ne U W b u tag (t^9) ((weak big).ρ 0)
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact walsh_fee big fee extra
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨inc (sub hy),inc (sub hx)⟩,rfl⟩
  have d : Fintype.card D ≤ t^300000 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^300000 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^samples)) ≤ t^300000 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp ys
  have all := walsh_card _ _ d sz
  have ds : Fintype.card D ≤ t^300000 * (2*t^300000) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have act := test_shift test m hw
  rw [show W⁻¹*((U y)⁻¹*U x)*W = (U y*W)⁻¹*(U x*W) by
    rw [mul_inv_rev]; simp only [mul_assoc]] at act
  have ep := mul_pos (turn_positive big i h) (tower_pos t 114150)
  have p := padded_motion b (by positivity) act (fix y hy x hx) (walsh_cost big ds d) (walsh_cost big all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 113930) (by decide)
    bound (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations
