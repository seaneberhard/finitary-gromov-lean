/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyFit
public import PowerGap.FitArithmetic

/-! A doubled reduced state after projection away from the common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

variable {t i h : ℕ} {big : 600001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

set_option exponentiation.threshold 1200000


omit [DecidableEq (Rot E)] [DecidableEq D] in
theorem fitted_projection (c : OrthonormalBasis (Twin s → D) ℝ F) (Q : Submodule ℝ E) :
    purity (splitSet s D) (Qᗮ.starProjection ∘ v) ≤
      ‖firstOp Qᗮ.starProjection (pack c (twinRows b s v))‖^2 := by
  rw [twin_project,mixedMass_comm]
  have w := mixedMass_split (splitSet s D) v (Qᗮ.starProjection ∘ v) Q
  rw [mixedMass_self] at w
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq w.symm

theorem fitted_purity {Q : Submodule ℝ E} (a : Ready big i h l U J K) (ord : s.card ≤ 335)
    (captures : Captures (relatives l U) _root_.id (t^190650)
      (scalarTrack t i h*tower t 109190) (tower t 109070)⁻¹ Q)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (c : OrthonormalBasis (Twin s → D) ℝ F)
    (move : InPlace b c l U (pack c (twinRows b s v)) (scalarTrack t i h*tower t 109189))
    (cost : (finrank ℝ E:ℝ) * (tower t 5 * (scalarTrack t i h*tower t 109189)) ≤
      scalarTrack t i h*tower t 109190) :
    (finrank ℝ E:ℝ)^2 * purity (splitSet s D) (Qᗮ.starProjection ∘ v) ≤
      (42*10^9)*(finrank ℝ E:ℝ) + 4000*(power t (190650-spreadDegree t (finrank ℝ E)))^2 := by
  let T := pack c (twinRows b s v)
  have n : Fintype.card (Twin s) ≤ 671 := by rw [twin_card,Fintype.card_coe]; omega
  have ms : 2*(Fintype.card (Twin s × UnitIndex J K):ℝ) ≤ 6000 := by
    simp only [Fintype.card_prod,UnitIndex,Fintype.card_fin]
    have m := Nat.mul_le_mul n (pair_dim J K)
    exact_mod_cast (show 2*(Fintype.card (Twin s) * finrank ℝ (pairSpace J K)) ≤ 6000 by omega)
  have d : (600001:ℝ) ≤ (finrank ℝ E:ℝ) := by
    exact_mod_cast (show 600001 ≤ finrank ℝ E from
      big.trans ((Nat.le_self_pow (by decide) _).trans a.rank))
  have pos : 0 < finrank ℝ E := by exact_mod_cast (show (0:ℝ) < (finrank ℝ E:ℝ) by linarith)
  have sm : (6000:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    refine (by norm_num : (6000:ℝ)^2 ≤ 600001^2).trans ?_
    exact_mod_cast (Nat.pow_le_pow_left big 2).trans
      ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 218898)).trans a.rank)

  refine (mul_le_mul_of_nonneg_left (fitted_projection b s v c Q) (sq_nonneg _)).trans ?_
  let g := spreadDegree t (finrank ℝ E)
  have gp : 1 ≤ g := by unfold g spreadDegree;omega
  have gu : g ≤ 190650 := by
    have := powerLength_hi t (finrank ℝ E)
    unfold g spreadDegree
    omega
  by_cases small : (finrank ℝ E:ℝ)*‖T‖ ≤ 1
  · have w := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (first_contract Qᗮ T) (Nat.cast_nonneg _)).trans small) 2
    rw [mul_pow] at w
    exact w.trans (by linarith only [d,sq_nonneg (power t (190650-g))])
  have n₀ : Fintype.card (Twin s) ≤ t^15000 :=
    n.trans ((show 671 ≤ t by omega).trans (Nat.le_self_pow (by decide) _))
  have count (j : ℕ) (p : 1 ≤ j) :
      2*(Fintype.card (Twin s × UnitIndex J K):ℝ) ≤ (power t j)^2 :=
    ms.trans ((by norm_num : (6000:ℝ) ≤ 600001).trans
      ((power_big big j p).trans (le_self_pow₀ (power_one big _) (by decide))))
  have f := early_fit b c a n₀ (inserts_stable b c a.left a.right)
    (fun _ => inserts_orth b c)
    (assembly_protected b c a.units pos (ms.trans sm) big a.rank (count _ (by decide)))
    (by omega : g ≤ 300000)
    (assembly_wide b c a.units pos (ms.trans sm) big a.rank (count _ gp))
    captures (le_of_not_ge small) move
  have e := long_purity b s v a ord norm flat harm c
    (mul_nonneg ((stage_δ big i).le.trans (track_base big i h)) (tower_pos _ _).le) move cost
  rw [← twin_norm b s v c] at e
  have g₀ : power t 190650 = power t g * power t (190650-g) := by
    rw [power_mul,Nat.add_sub_of_le gu]
  rw [g₀] at e
  exact fit_arithmetic e (norm_nonneg _) (Nat.cast_nonneg _)
    ((by norm_num : (2:ℝ) ≤ 600001).trans (power_big big _ gp)) f (norm_nonneg _)
    ((twin_inserts b s v c a.units harm norm pos (ms.trans sm)).trans ms)

end Sketch
end BGT.Gap.Power.Rotations
