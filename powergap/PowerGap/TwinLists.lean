/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinPurity
public import PowerGap.TwinCost

/-! A family of short sampling lists now suffices even at orders that grow with the block dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem twin_headroom (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (i h : ℕ) :
    (finrank ℝ E:ℝ) * (tower t 5 * (blockTrack t i h*tower t 1164959)) ≤
      blockTrack t i h*tower t 1164960 := by
  have p := (block_δ big i).le.trans (block_base big i h)
  rw [mul_left_comm (tower t 5),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p
  let A := tower t 1164959
  have g : 0 ≤ A := (tower_pos _ _).le
  have k := tower_mono big (by decide : 5 ≤ 1164959)
  refine (mul_le_mul (strong_dim big dim 1164959 (by decide))
    (mul_le_mul_of_nonneg_right k g) (mul_nonneg (tower_pos _ _).le g) g).trans ?_
  rw [← sq,← pow_succ']
  exact tower_raise big (by decide) (by omega)

theorem twin_lists {l m u : ℕ} (a : Ready big i h s U J K)
    {v : (I → D) → E} (ord : Fintype.card I ≤ t^l) (room : l+u < m)
    (low : 460000 ≤ u)
    (budget : (power t (splitSize t (finrank ℝ E)))^2 ≤ (finrank ℝ E:ℝ)*power t (u-600))
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fix : ∀ V ∈ relatives s U,
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ blockTrack t i h*tower t 1164959)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    ∃ w : I → Table (Fin (t^m)) D,
      ‖sampled w v - raw v‖^2 ≤
        (power t 3000518)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E) ∧
      padEnergy w v ≤ 4*Fintype.card (I → Fin (t^m)) := by
  have tp : 0 < t := by omega
  have : NeZero (t^m) := ⟨by positivity⟩
  let d : ℝ := finrank ℝ E
  have dp : 0 < d := (power_pos big _).trans_le (Nat.cast_le.mpr a.rank)
  have mp := power_pos big m
  have up := power_pos big u
  let x := (Fintype.card I:ℝ)*(2/power t m)
  have r : x ≤ (power t u)⁻¹ := twin_fraction big ord room
  have size : (Fintype.card I : ℝ)*(2 / Fintype.card (Fin (t^m))) ≤ 1/2 := by
    rw [Fintype.card_fin]
    refine r.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 6000001).trans (power_big big _ (by omega)))
  let w := (10^7*d+1800*(power t (splitSize t (finrank ℝ E)))^2)/d^2
  have bound (S : Finset I) (small : S.card ≤ 6) : purity (splitSet S D) v ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity : 0 < d^2),mul_comm]
    let f := EuclideanSpace.basisFun (Twin S → D) ℝ
    refine twin_purity b S v a (by omega) norm flat harm f
      (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos t 1164959).le)
      (fun V hV => (twin_motion b S v c f V norm).trans (fix V hV))
      (twin_headroom big a.dim i h)
  have q := twin_variance (Fin (t^m)) norm (by unfold w; positivity) bound size
  have xp : 0 ≤ x := by unfold x; positivity
  have cost := twin_cost big low dp (Nat.cast_le.mpr a.dim) budget xp r
  rw [Fintype.card_fin] at q
  let z := (power t 3000518)⁻¹ * samplingScale (power t 3000001) d
  have zp : 0 < z := mul_pos (inv_pos.mpr (power_pos big _)) (div_pos (power_pos big _) dp)
  have k : 2*(2*x*w+2*x^7) ≤ z := cost
  obtain ⟨y,hy,e⟩ := joint_budget _ _ (half_pos zp) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (show 2*x*w+2*x^7 ≤ z/2 by linarith only [k])) (pad_bound _ norm size)
  exact ⟨y,hy.trans_eq (mul_div_cancel₀ _ (by norm_num)),e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
