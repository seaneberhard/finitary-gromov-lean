/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAcrossChart

/-! The one-slot operator bounds apply directly to any moving family on two slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}


variable {y : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem slot_acts {g : A₀ → E →L[ℝ] E} (dp : 0 < (finrank ℝ E:ℝ))
    (h : (finrank ℝ E:ℝ) * ‖slotCov univ g‖ ≤ 3) (w : E) :
    ∑ j, ‖g j w‖^2 ≤ (3/(finrank ℝ E:ℝ))*‖w‖^2 := by
  rw [← slot_sq,sq]
  rw [mul_comm] at h
  refine (real_inner_le_norm _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ dp).mpr h) (norm_nonneg _))) (norm_nonneg _)

theorem Selected.moving_slots (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (size : ∑ j, ‖y j‖^2 ≤ 1)
    (move : moves (relatives u B) (fun U => congrIsometry U U) y
      (pairScale t * rankTime t k η i)) :
    SliceFlat (clip Cᗮ ∘ y) (3/(finrank ℝ E:ℝ)) := by
  have dec : Decomposes (mat (raw y)) univ y := by
    intro v w
    rw [raw_at,sum_inner]
    simp only [real_inner_smul_left]
  obtain ⟨big,dim,hi⟩ := pair_room z.big
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b 31499700
  have room := (power_mono b (by decide : 31499700 ≤ (53999000:ℕ))).trans
    (show power t 53999000 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have dp := p.trans_le room
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have fee := (pair_budget big ((Nat.cast_le.mpr z.dim).trans dim) hi p room time).1
  obtain ⟨l,r⟩ := d.pair_slots z le_rfl stop ext dec size (move.comm size) fee (subset_refl _)
  rw [← slot_lg univ (fun j => squash Cᗮ (y j))] at l
  rw [← slot_rg univ (fun j => squash Cᗮ (y j))] at r
  constructor
  · intro w
    simp only [Function.comp_apply,clip_apply,mat_vec]
    exact slot_acts dp l w
  intro w
  simp only [Function.comp_apply,clip_apply,mat_vec]
  exact slot_acts dp r w


end Front
end BGT.Gap.Power.Rotations
