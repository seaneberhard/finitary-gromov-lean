/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankExpense
public import PowerGap.Ready

/-! Passing a scalar restriction through the two choices of minimum rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {ρ : ℝ} {r h : ℕ}

omit [Finite I] in
theorem ScalarCells.widen {m k : ℕ} {τ ε η : ℝ} (a : ScalarCells u B J K r m τ ε η)
    (le : r ≤ k) : ScalarCells u B J K k m τ ε η := by
  intro f fee
  obtain ⟨w,sub,ne,c,g⟩ := a f fee
  refine ⟨w,sub,ne,c,fun x hx => ⟨?_,?_⟩⟩
  · intro P p
    exact ((g x hx).1 P p).imp (fun e => e.trans_le le) (fun e => e.trans_le le)
  intro Y y
  obtain ⟨b,c,d,e,z⟩ := (g x hx).2 _ y
  exact ⟨b,c,d,e,z.relax (Nat.mul_le_mul_left _ le) le_rfl⟩

variable {big : 6000001 ≤ t} [DecidableEq (Rot F)]

omit [FiniteDimensional ℝ E] in
theorem SecondBlock.mass (a : SecondBlock big i r ρ s A) (high : t^1856900 < finrank ℝ F)
    (b : Retained s A (t^(cellIndex t (finrank ℝ F))) ρ (blockStages r big a.dim a.index) h u B L R) :
    2^(finrank ℝ F*t^1619997) ≤ Rotations.price u B ((weak big).ρ 0) := by
  have ne : u.Nonempty := by
    have e := (by positivity : 0 < (2:ℕ)^(2*(finrank ℝ F*t^1619997))).trans_le
      (a.bits.trans b.price_ok)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left e).trans_le (cost_le_card _ _ _))
  have dp := (block_δ big i).le.trans (block_base big i h)
  have wp : 0 ≤ (weak big).ρ 0 := by
    change 0 ≤ widthAt (t^300000) 3 0
    norm_num [widthAt]
  have f := b.track.square_price ne wp dp (block_width big a.index a.width b.stage) b.rank
  have cost := a.bits.trans (b.price_ok.trans (Nat.mul_le_mul_left _ f))
  rw [← mul_assoc (2^(h*t^(cellIndex t (finrank ℝ F)))),← pow_add] at cost
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^(h*t^(cellIndex t (finrank ℝ F))+(18+3)*(h*t^r*(h*t^r))))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) cost
  have k := a.price high b.stage
  omega

omit [Finite I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Pressure.adjust [DecidableEq (Rot E)] (cap : Pressure big i s A 4)
    (sub : u ⊆ s) (a : Tracks u A B L R (blockTrack t i h))
    (q : ℕ) (len : 2*q ≤ 2^(t^1619975)) : Cap u B q (2^(t^4620004)) (adjustedWidth t i h q) := by
  have p := block_δ big i
  have d := block_base big i h
  refine (cap q len).pullback a sub (p.le.trans d) (by positivity) ?_
  unfold adjustedWidth
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg q : 0 ≤ (q:ℝ)),
    mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p.le]

end BGT.Gap.Power.Rotations
