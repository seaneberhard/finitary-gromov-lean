/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Ready

/-! The scalar family retains the full weak entry price. Failure of a strict gain would force arbitrarily large examples satisfying all the strengthened conditions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t i h : ℕ} {big : 600001 ≤ t} {I F E : Type} [Finite I]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E}

theorem track_base (big : 600001 ≤ t) (i h : ℕ) :
    (strong big).δ i ≤ scalarTrack t i h :=
  le_mul_of_one_le_right (stage_δ big i).le (one_le_pow₀ (one_le_pow₀ (tower_one _ _)))

omit [FiniteDimensional ℝ E] in
theorem Retained.mass {m : ℕ} (e : t^554397 ≤ m) {dim : finrank ℝ F ≤ t^300000} {hi : i*t^119175 < t^300000}
    (a : Retained s A (t^389200) ((strong big).ρ i) (scalarStages big dim hi) h u B L R)
    (many : 2^(2*m) ≤ price s A ((strong big).ρ i)) :
    2^m ≤ price u B ((weak big).ρ 0) := by
  have ne : u.Nonempty := by
    have e := (by positivity : 0 < (2:ℕ)^(2*m)).trans_le (many.trans a.price_ok)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left e).trans_le (cost_le_card _ _ _))
  have dp := (stage_δ big i).le.trans (track_base big i h)
  have wp : 0 ≤ (weak big).ρ 0 := by
    change 0 ≤ widthAt (t^300000) 3 0
    norm_num [widthAt]
  have f := a.track.price_bound ne wp dp (scalar_width big hi a.stage) a.rank
  have cost := many.trans (a.price_ok.trans (Nat.mul_le_mul_left _ f))
  rw [← mul_assoc,← pow_add] at cost
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^(h*t^389200+(18+3)*(h*t^119175*finrank ℝ F)))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) cost
  have k := scalar_expense big a.stage dim
  omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Retained.rank_after {dim : finrank ℝ F ≤ t^300000} {hi : i*t^119175 < t^300000}
    (a : Retained s A (t^389200) ((strong big).ρ i) (scalarStages big dim hi) h u B L R)
    (large : t^277199 ≤ finrank ℝ F) : t^277198 ≤ finrank ℝ E := by
  have p : 0 < t := by omega
  have b : h*t^119175 ≤ t^119176 :=
    (Nat.mul_le_mul_right _ (a.stage.trans (by omega : 2 ≤ t))).trans_eq (pow_succ' _ _).symm
  have c := power_add (k := 277199) (a := 277198) (b := 119176) (by omega : 2 ≤ t)
    (by decide) (by decide)
  have e := a.rank
  omega

variable [DecidableEq (Rot F)]

omit [Finite I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Bounded.pass [DecidableEq (Rot E)] (cap : Bounded big i s A)
    (sub : u ⊆ s) (a : Tracks u A B L R (scalarTrack t i h))
    (q : ℕ) (len : 2*q ≤ 2^(t^260000)) : Cap u B q (2^(t^577204)) (scalarWidth t i h q) := by
  have p := stage_δ big i
  have d := track_base big i h
  have c : Cap s A q (2^(t^577204))
      (2*(2*(q:ℝ)*(strong big).δ i + (((2^(t^260000):ℕ):ℝ)^100)⁻¹)) := cap q len
  apply c.pullback a sub (p.le.trans d) (by positivity)
  unfold scalarWidth
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg q : 0 ≤ (q:ℝ))]

theorem Strong.ready (a : Strong big i s A)
    (many : 2^(2*t^554399) ≤ price s A ((strong big).ρ i)) (cap : Bounded big i s A) :
    ReadyBlock t := by
  classical
  have tp : 0 < t := by omega
  have pos := (by positivity : 0 < t^277199).trans_le a.rank
  have dim := (Nat.le_add_right _ _).trans a.room
  have hi : i*t^119175 < t^300000 := by have e := a.room; omega
  have ns : NoSplitAfter s A (t^119175) (3*t^389200) ((strong big).ρ i) ((strong big).τ i) :=
    fun v sub keep => a.stable v sub (keep.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (stage_price big))))
  obtain ⟨h,E,e₁,e₂,e₃,u,B,L,R,J,K,b⟩ := scalar_block ns (stage_rank big a.rank)
    (scalarStages big dim hi)
  have size := b.mass (Nat.pow_le_pow_right tp (by decide : 554397 ≤ 554399)) many
  have cost : t^554397 ≤ finrank ℝ E * t^277199 := by
    rw [show (554397:ℕ) = 277198+277199 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (b.rank_after a.rank)
  have inc := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have bits := b.mass cost ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ inc))).trans a.bits)
  have ne : u.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^554399)).trans_le
    (size.trans (cost_le_card _ _ _)))
  have d := (LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective).trans dim
  exact ⟨big,I,E,_,e₁,e₂,e₃,_,i,h,u,B,J,K,hi,b.stage,d,b.rank_after a.rank,size,bits,b.units,b.left,
    b.right,b.cells ns (stage_rank big a.rank) ne,cap.pass b.sub b.track⟩

theorem no_ready (big : 600001 ≤ t) (h : ¬ ReadyBlock t) :
    LimitedExpansion (strong big) (2^(t^260000)) (t^577204) := by
  intro I E f e₁ e₂ e₃ d i s U _ space rank dens mass stop
  have a : Strong big i s U :=
    ⟨large_space big rank (by decide),space,massive big mass (by decide),
      dens.linear_bits big (by decide),stop⟩
  by_contra! no
  refine h (a.ready (surplus big mass) ?_)
  intro q len u sub sep
  exact le_of_not_gt fun large => by
    obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
    exact (sep X hx Y hy ne).not_ge small

theorem from_ready (h : ∀ᶠ t : ℕ in atTop, ¬ ReadyBlock t) : RotationSaving := by
  apply OneParameter.saving
  obtain ⟨T,H⟩ := eventually_atTop.1 h
  refine ⟨max T 600001,fun t hi => ?_⟩
  obtain ⟨ht,big⟩ := max_le_iff.mp hi
  apply upgrade (r := 288600) (j := 11401) (l := 260000) (by omega)
    (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
  intro u tu F _ _ _ _ A B dim
  have bu := big.trans tu
  exact limited_of_expansion (strong bu) (strong_fine bu) (no_ready bu (H u (ht.trans tu))) A B dim

universe u

theorem ready_obstruction
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, ReadyBlock t :=
  fun h => bad (gain_of_rotations (from_ready h))

end BGT.Gap.Power.Rotations
