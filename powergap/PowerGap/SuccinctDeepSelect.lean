/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctDeepStop

/-! Lift a second rank selection back to its input family, without changing the word length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t u v d i j q : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s y : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {ρ : ℝ}
variable [DecidableEq (Rot F)]

set_option maxHeartbeats 350000 in
theorem deep_select (big : 6000001 ≤ v) (lo : v^817751 ≤ finrank ℝ F)
    (hi : finrank ℝ F ≤ v^843016)
    (ex : RankExpansion (Deep.outer big) (v^815701) v (Deep.stageCount v-v^17905)
      Deep.blockRank (2^(v^817727)) (v^1978227) (v^900001))
    (seed : 2^(finrank ℝ F*v^817751) ≤ price s A ((Deep.outer big).ρ 0)) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ 2^(v^817727) ∧
      ¬ Cap s A k (2^(v^1978227)) (k*(↑(2^(v^348275):ℕ):ℝ)⁻¹) := by
  classical
  have vp : 0 < v := by omega
  have pos : 0 < finrank ℝ F := lt_of_lt_of_le (pow_pos vp _) lo
  have start := (one_lt_pow₀ (by decide : (1:ℕ) < 2)
    (Nat.mul_pos pos (pow_pos vp 817751)).ne').trans_le seed
  have room : Roomy (Deep.outer big) := by unfold Deep.outer; apply roomy_geometric
  obtain ⟨j,E,b₁,b₂,b₃,u,B,L,R,_,sub,dp,space,idx,tracks,dens,rank,mass,stop⟩ :=
    rank_selection (tighter (Deep.outer big) room) (by omega) Deep.blockRank_steps
      (fun e => Nat.pow_le_pow_right vp (Deep.blockRank_base e))
      (Deep.adjusted_power_room big (by decide))
      (by refine (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans ?_; unfold Deep.stageCount;rw [← pow_add])
      (hi.trans (Nat.pow_le_pow_right vp (by decide : 843016 ≤ 900001))) (deep_slots big lo hi)
      start (dense_linear le_rfl (deep_dense big _) seed)
  obtain ⟨k,len,f,a,b,apart⟩ := ex j u B dp space space idx rank dens mass stop
  have more : 1 < f.card := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt b
  have kp : 0 < k := by
    by_contra! z
    have g := card_le_card a
    rw [show k=0 by omega,pow_zero] at g
    exact more.not_ge (g.trans_eq (by simp))
  refine ⟨k,kp,len,?_⟩
  intro cap
  have small := deep_delta big (lt_of_lt_of_le idx (Nat.sub_le _ _))
  have x : 0 < (↑(2^(v^348275):ℕ):ℝ) := by positivity
  have le : (↑(2^(v^348275):ℕ):ℝ)⁻¹ ≤ (Deep.outer big).δ j := by
    rw [← one_div,div_le_iff₀ x,mul_comm]
    exact le_trans (by norm_num) small
  change Tracks u A B L R (3/4*(Deep.outer big).δ j) at tracks
  have cp : 0 ≤ (Deep.outer big).δ j := (inv_nonneg.mpr x.le).trans le
  refine b.not_ge (cap.pullback tracks sub (by positivity) (by positivity) ?_ f a apart)
  have y : (0:ℝ) ≤ ((↑(2^(v^817727):ℕ):ℝ)^100)⁻¹ := by positivity
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k),y]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
