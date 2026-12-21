/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLines
public import PowerGap.PairMass
public import PowerGap.PairSmallCost

/-! Start the covariance induction with unprojected lists and a common recording of the pair eigenspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000
variable {X I D E : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {t i h : ℕ} {big : 6000001 ≤ t}
  {L : Type} [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E}

theorem mass_lists (a : Ready big i h s U J K) (b : OrthonormalBasis D ℝ E)
    (ord : Fintype.card I ≤ t^65)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (blockTrack t i h*tower t 912960))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    ∃ u : I → Table (Fin (t^1619864)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 3000518)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^1619864)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^1619864) := ⟨by positivity⟩
  have fit : (Fintype.card I:ℝ)*(2/(Fintype.card (Fin (t^1619864)):ℝ)) ≤ 1/2 := by
    rw [Fintype.card_fin]
    refine (sample_fit big ord).trans ?_
    rw [div_le_div_iff₀ (power_pos big _) (by norm_num)]
    linarith only [power_big big 1619799 (by decide)]
  have sz : t^((splitSize t (finrank ℝ E))+(splitSize t (finrank ℝ E))+520) ≤ t^1619799*finrank ℝ E := by
    have h := Nat.le_log_of_pow_le (by omega : 1 < t) a.rank
    have pos := (pow_pos tp _).trans_le a.rank
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self t pos.ne'))
    rw [← pow_add]
    refine Nat.pow_le_pow_right tp ?_
    have split_bound := (rank_lines h).2
    omega
  have dp : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr ((pow_pos tp _).trans_le a.rank)
  have p := small_debit big a.dim sz ord dp (norm_nonneg _) flat
  have z : ∑ j, purity (splitAt j D) v ≤
      (Fintype.card I:ℝ)*((512*(power t (splitSize t (finrank ℝ E))*‖mat (raw v)‖))^2+2*(power t (pairIndex t (finrank ℝ E)))⁻¹) := by
    refine (sum_le_sum fun j _ => Ready.pair_mass a norm (fixed j) (harm j)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have f : ∑ A ∈ (univ : Finset I).powersetCard 2, purity (splitSet A D) v ≤ (Fintype.card I:ℝ)^2 := by
    refine (sum_le_sum (fun A _ => (purity_le (splitSet A D) v).trans
      ((pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2)))).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_le_pow _ _
  have q := ordered_variance _ norm z f fit
  let r := (power t 3000518)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)
  have ap : 0 < r := mul_pos (inv_pos.mpr (power_pos big _)) (div_pos (power_pos big _) dp)
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by rw [Fintype.card_fin]; change _ ≤ (power t 3000518)⁻¹ * _ / 2; exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr p)) (pad_bound _ norm fit)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
