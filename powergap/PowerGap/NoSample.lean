/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCover
public import PowerGap.ScaledRoom

/-! A large adjusted family cannot have a flat unit tensor with the stated tests and pairwise slices. The case of no remaining slots is included. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 1200000

variable {t i h d k : ℕ} {big : 600001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

theorem recording_room (big : 600001 ≤ t) (dp : 0 < d) (rk : k ≤ t^277380) :
    d*t^277425 + (18+3)*(k*d) < d*t^277499 := by
  have p : 1 < t := by omega
  rw [← mul_assoc (18+3)]
  apply scaled_joint dp
  have b : (18+3)*k ≤ t^277430 := by
    refine (Nat.mul_le_mul (show 18+3 ≤ t by omega) rk).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact ((Nat.add_le_add_left b _).trans
    (power_add (k := 277440) p (by decide) (by decide))).trans_lt
      (Nat.pow_lt_pow_right p (by decide))

theorem sample_cover (big : 600001 ≤ t) (dp : 0 < finrank ℝ E) (dim : finrank ℝ E ≤ t^300000)
    (cut : (defect Y).toLinearMap.IsSymmetric)
    (small : ‖vec (defect Y)‖^2 ≤ power t 277360)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*mat Y‖ ≤ (tower t 4)⁻¹) :
    2^(finrank ℝ E*t^277425) * price r U ((weak big).ρ 0) < 2^(finrank ℝ E*t^277499) := by
  obtain ⟨P,size,e⟩ := discarded big cut small
  have p : price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ E)) := by
    obtain ⟨f,b,c⟩ := realization r (fun x => columns P (U x)) ((2:ℝ)^18)⁻¹
    refine cells.bound ⟨f,b.trans (columns_cost P r U 18),fun x hx y hy ne same => ?_⟩
    exact recovered big dim e (c _ hx _ hy ne same) (near _ hx _ hy)
  refine (Nat.mul_le_mul_left _ p).trans_lt ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (recording_room big dp size)

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem no_sample (a : Ready big i h s U J K)
    (ord : Fintype.card I ≤ t^56530) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (scalarTrack t i h*tower t 57060))
    (test : ∀ V ∈ relatives s U, TracksTest b v V (scalarTrack t i h*tower t 57060))
    (pairs : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (scalarTrack t i h*tower t 57060))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    False := by
  have tp : 0 < t := by omega
  have : Nonempty D := Fintype.card_pos_iff.mp
    (((by positivity : 0 < t^277498).trans_le a.rank).trans_eq
      (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨u,near,en⟩ := sample_from_pairs a b ord norm.le flat pairs harm
  obtain ⟨r,_,_,keep,m⟩ := probe_cell a b ord test u en
  have small := sampled_fit a norm flat fixed near
  exact (a.bits.trans keep).not_gt
    (sample_cover big ((by positivity : 0 < t^277498).trans_le a.rank) a.dim (defect_symm _ _) small m)

end Sketch
end BGT.Gap.Power.Rotations
