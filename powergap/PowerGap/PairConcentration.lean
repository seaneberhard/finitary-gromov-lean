/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairPrecision
public import PowerGap.RectanglePair
public import PowerGap.SingleRecord
public import PowerGap.PairWeight

/-! Capture the left outputs of all large eigenvectors at once, after recording their entire invariant space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

variable {t i h : ℕ} {big : 6000001 ≤ t} {H : Submodule ℝ (E ⊗[ℝ] E)}
  [Finite I] [DecidableEq (Rot E)]

theorem Ready.pair_rows (a : Ready big i h s U J K)
    (fixed : Fixed (relatives s U) (fun V => congrIsometry V V)
      H.starProjection (blockTrack t i h*tower t 913010))
    (dim : finrank ℝ H ≤ t^(pairIndex t (finrank ℝ E))) {G : Submodule ℝ (E ⊗[ℝ] E)}
    (inc : G ≤ H) (cols : finrank ℝ G ≤ t^(columnIndex t (finrank ℝ E))) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      ∀ Y ∈ G, ‖Y‖ = 1 → PairHarmonic J K Y → 1/16 ≤ ‖firstOp Q.starProjection Y‖ := by
  have p := (block_δ big i).le.trans (block_base big i h)
  have ep := mul_nonneg p (tower_pos t 913010).le
  have ee := mul_nonneg p (tower_pos t 913025).le
  have m := mass_record big dim cols
  have hom : ∀ z ∈ s, Fixed s (fun x => congrIsometry ((U z)⁻¹*U x) ((U z)⁻¹*U x))
      H.starProjection (blockTrack t i h*tower t 913010) :=
    fun z hz x hx => fixed _ (mem_image.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,rfl⟩)
  obtain ⟨u,V,hard,act⟩ := ScalarCells.pair_rectangle a.cells hom inc (mass_fit big i h) m
  have cap : ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures u V (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 913025) (tower t 912840)⁻¹ Q := by
    apply CaptureBudget.common (m := 2^(t^912850)) (g := (tower t 912860)⁻¹)
      (τ := (outer big).τ i-4*blockTrack t i h)
    refine ⟨hard,capture_dim big a.rank,ee,inv_pos.mpr (tower_pos _ _),?_,
      inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
    all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
    · exact mass_capture big a.dim a.stage
    · exact capture_small big a.dim
    · exact capture_large big a.dim
  obtain ⟨Q,rank,q⟩ := cap
  refine ⟨Q,rank,fun Y hy yn kill => ?_⟩
  have fit : Fits (mat Y) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
    a.cells.fixed_vector (fun V => congrIsometry V V) mat mat_bound mat_act
      hom ep (mass_fits big i h) (by simpa only [one_mul] using
        (mass_record big dim (k := 1) (one_le_pow₀ (by omega : 1 ≤ t)))) ⟨Y,inc hy⟩ yn.le
  have md := mass_dim big a.rank
  have pos : 0 < finrank ℝ E := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  have ok : blockTrack t i h*tower t 913025 ≤ (outer big).τ i-4*blockTrack t i h := by
    refine le_trans ?_ (mass_capture big a.dim a.stage)
    rw [inv_inv]
    have z := le_mul_of_one_le_left ee (tower_one t 912850)
    have w := le_mul_of_one_le_left (ee.trans z) (tower_one t 912860)
    exact (z.trans w).trans (le_mul_of_one_le_left (ee.trans (z.trans w))
      (one_le_pow₀ (by exact_mod_cast pos)))
  have b := mass_peel big a.dim i h
  obtain ⟨P,rk,mv,fl,_⟩ := peel_move yn.le hard pos (by omega) (act Y hy yn) (b.trans ok)
  have f : Fixed u V P.starProjection (blockTrack t i h*tower t 913025) :=
    fun x hx => (mv x hx).trans b
  have tiny : threshold t ≤ 1/2 :=
    inv_le_of_inv_le₀ (by norm_num) (by
      rw [one_div,inv_inv]
      exact_mod_cast (show 2 ≤ t^890000 from (by omega : 2 ≤ t).trans
        (le_self_pow₀ (by omega) (by decide))))
  obtain ⟨w,x,y,z,k⟩ := fit
  refine weight_transfer yn (RankError.first_weight (a.units.scaled w x y z) k yn (kill w x y z)
    md ((pair_tail big a.dim).trans (by linarith only [tiny])) fl) ?_
  refine (first_capture q rk.le f (inv_nonneg.mpr (tower_pos _ _).le) Y).trans ?_
  rw [yn,mul_one,one_div]
  exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (tower_big big _ (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
