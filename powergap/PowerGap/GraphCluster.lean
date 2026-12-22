/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GraphRows

/-! The graph kernel makes the contribution of near involutions too small. Failure of the stronger trace dichotomy therefore produces a cell of small diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E] [DecidableEq (Rot E)] {L : Finset (Rot E)}

set_option maxHeartbeats 650000 in
theorem concentrated_rows {ℓ : ℕ} (fit : ℓ+8 < 311577) (big : 6000001 ≤ t) (rank : t^1577996 ≤ finrank ℝ E)
    (p : ScalarList J K) (ne : a.Nonempty)
    (hi : invPower t (ℓ+3) ≤ meanScore a) (one : 1 ∈ L)
    (mem : ∀ U ∈ a, ∀ V ∈ a, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    ∃ f ⊆ a, f.Nonempty ∧ a.card ≤ 2^(20*finrank ℝ E)*f.card ∧
      ∀ Y ∈ f, ∀ Z ∈ f, separation Y Z ≤ invPower t 100/2 := by
  obtain ⟨X,x,u,sub,n,c,dir,ph,h⟩ := anchored_phase fit big rank p ne hi one mem bad
  let A := fun Y => X⁻¹*Y
  have cheap := (row_afford big rank (blade_dim (E := E))).trans
    (invPower_mono big (by omega : ℓ+4 ≤ 371000))
  have small := invPower_gain big (by omega : (ℓ+3) < (ℓ+4)) (by norm_num : (8:ℝ) ≤ 6000001)
  have margin : invPower t (ℓ+4)+2*(rowLoss (finrank ℝ E):ℝ)⁻¹*finrank ℝ (Blade E) ≤
      ‖frame (rotMean a)‖^2/4 := by
    change _ ≤ meanScore a/4
    linarith only [small.trans hi,cheap]
  obtain ⟨Y,y,w,us,m,e,z⟩ := kernel_rows n (rowLoss_pos _) (invPower_pos big (ℓ+4)).le
    point (fun U => blade (A U)) dir (fun _ _ => point_unit _) (fun _ _ => blade_unit _) margin
  have high (Z : Rot E) (hz : Z ∈ w) :
      1-bias J (Y⁻¹*Z) ≤ invPower t ((ℓ+4+100)+(ℓ+4+100)) := by
    have eq : (A Y)⁻¹*A Z = Y⁻¹*Z := by unfold A; group
    obtain ⟨low,det⟩ := z Z hz
    rw [point,point,frame_pair,← eq] at low
    rw [← eq]
    have m' : (A Y)⁻¹*A Z ∈ L := by rw [eq]; exact mem _ (sub y) _ (sub (us hz))
    exact phase_filter (z := 0) (l := ℓ) (by omega) big p one bad (ctr _ (mem _ x _ (sub y)))
      (ctr _ (mem _ x _ (sub (us hz)))) (ph _ y) (ph _ (us hz)) (h _ y _ (us hz))
      m' (low.trans (le_abs_self _)) ((row_detect big finrank_pos).trans_le det)
  obtain ⟨f,fw,good,bound,gap⟩ := scalar_part (X := Y) big rank p m
    (fun Z hz => (high Z hz).trans (invPower_mono big (by omega)))
  refine ⟨f,fw.trans (us.trans sub),good,?_,gap⟩
  refine (c.trans (Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ bound)))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_succ,rowLoss,← pow_mul,
    show 4*finrank ℝ E*(3+1+1) = 20*finrank ℝ E by ring]

end Sketch
end BGT.Gap.Power.Rotations
