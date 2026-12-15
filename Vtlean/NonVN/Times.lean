import Vtlean.NonVN.Motion
import Vtlean.NonVN.WalkPacking

/-!
# Range of useful remaining walk lengths and exceptional probability

The finite-scale entropy estimate is summed over the remaining walk
length. We work entirely with natural floors.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {ρ F V R x C : ℝ} {k m : ℕ}

/-- N and the lower cutoff. We use all remaining times m strictly
larger than the floor of ρ²/F⁴. -/
def lastTime (ρ F : ℝ) := ⌊ρ^2/F^2⌋₊
def firstCut (ρ F : ℝ) := ⌊ρ^2/F^4⌋₊
def spreadTime (ρ F : ℝ) := (ρ*F^4)^2

theorem tail_errors (hV : 1 ≤ V) (hF : 8*(1+V) ≤ F) :
    2*exp (V-F^2/8) ≤ 1/2 ∧ 2*exp (V-F^2/8)*V ≤ 1 := by
  have hp : 0 < 1+V := by linarith
  have hu : 2*exp (V-F^2/8) ≤ 1/(1+V) := by
    calc
      _ ≤ exp 1*exp (V-F^2/8) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le
      _ ≤ exp (-V) := by
        rw [←Real.exp_add,exp_le_exp]
        nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 8*(1+V)) hF 2]
      _ ≤ _ := by
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp V])
  constructor
  · exact hu.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  · exact (mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ V)).trans
      (by rw [one_div,inv_mul_le_iff₀ hp]; linarith)

theorem scale_le_quarter (j : Fin k) (hx : 0 ≤ x) :
    scale x j ≤ exp (x/4) := by
  have he : exponent j ≤ 1/4 := by
    unfold exponent
    linarith [show 0 ≤ (j.val:ℝ)/(8*k) by positivity, show (0:ℝ) ≤ 1/(13*k) by positivity]
  unfold scale
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right he hx]

theorem scale_ge_six (j : Fin k) (hx : 0 ≤ x) :
    factor x k ^ 6 ≤ scale x j := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have he : x/(52*k) ≤ x/52 :=
    div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
  unfold scale factor
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right (exponent_ge j) hx]

theorem good_scale_time (j : Fin k) (hx : 0 ≤ x) :
    spreadTime (scale x j) (factor x k) ≤ exp (x/2) := by
  unfold spreadTime scale factor
  rw [← Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,exp_le_exp]
  push_cast
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have he : exponent j*x + 4*(x/(52*k)) = x/4 - (j.val:ℝ)*x/(8*k) := by
    unfold exponent
    field_simp
    ring
  rw [he]
  linarith [show 0 ≤ (j.val:ℝ)*x/(8*k) by positivity]

structure Times (ρ F R : ℝ) : Prop where
  big : 2 ≤ F
  scale : F^6 ≤ ρ
  fits : ρ^2 ≤ R

namespace Times
variable (h : Times ρ F R)
include h

theorem F_pos : 0 < F := by linarith [h.big]
theorem F_one : 1 ≤ F := by linarith [h.big]
theorem radius : 1 ≤ ρ := (one_le_pow₀ h.F_one).trans h.scale
theorem pos : 0 < ρ := by linarith [h.radius]
theorem half : ρ/2 ≤ R := by nlinarith [h.radius,h.fits]

theorem interval : firstCut ρ F ≤ lastTime ρ F :=
  Nat.floor_mono (div_le_div_of_nonneg_left (sq_nonneg ρ) (pow_pos h.F_pos _)
    (pow_le_pow_right₀ h.F_one (by norm_num)))

theorem upper : F^2*(lastTime ρ F:ℝ) ≤ ρ^2 := by
  have hf := h.F_pos
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < F^2)]
  exact Nat.floor_le (by positivity)

theorem end_le : (lastTime ρ F:ℝ) ≤ R :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h.F_one : 1 ≤ F^2)).trans
    (h.upper.trans h.fits)

theorem log_range :
    log F ≤ log ((lastTime ρ F:ℝ)+1)-log ((firstCut ρ F:ℝ)+1) := by
  have hf := h.F_pos
  have hρ2 : F^4 ≤ ρ^2 := (pow_le_pow_right₀ h.F_one (by norm_num : (4:ℕ) ≤ 6)).trans
    (h.scale.trans (by nlinarith [h.radius]))
  have hb : 1 ≤ ρ^2/F^4 := (one_le_div (by positivity : 0 < F^4)).mpr hρ2
  have hfirst : (firstCut ρ F:ℝ)+1 ≤ 2*(ρ^2/F^4) := by
    unfold firstCut
    linarith [Nat.floor_le (by positivity : 0 ≤ ρ^2/F^4)]
  rw [le_sub_iff_add_le,←log_mul hf.ne' (by positivity)]
  apply log_le_log (by positivity)
  apply le_trans _ (Nat.lt_floor_add_one (ρ^2/F^2)).le
  calc
    _ ≤ F*(2*(ρ^2/F^4)) := mul_le_mul_of_nonneg_left hfirst hf.le
    _ ≤ F*(F*(ρ^2/F^4)) := by gcongr; exact h.big
    _ = _ := by field_simp

omit h in
theorem early (hm : firstCut ρ F < m) : ρ^2/F^4 < (m:ℝ) :=
  (Nat.lt_floor_add_one _).trans_le (by rw [←Nat.cast_succ]; exact Nat.cast_le.mpr hm)

theorem time_large (hm : firstCut ρ F < m) : F^2 ≤ (m:ℝ) := by
  have hf := h.F_pos
  apply le_trans _ (early hm).le
  rw [le_div_iff₀ (by positivity : 0 < F^4)]
  exact le_trans (le_of_eq (by ring : F^2*F^4 = F^6)) (h.scale.trans (by nlinarith [h.radius]))

theorem lower_cut (hm : firstCut ρ F < m) : spreadTime ρ F/F^13 ≤ (m:ℝ) := by
  have hf := h.F_pos
  apply le_trans _ (early hm).le
  unfold spreadTime
  rw [mul_pow,←pow_mul]
  calc
    _ = ρ^2/F^5 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_right₀ h.F_one (by norm_num))

theorem rounding_cost {L : ℝ} (hm : firstCut ρ F < m) (hL : 1/F ≤ L) :
    (3*(ρ/F^3))^2 ≤ 64*m*L := by
  have hf := h.F_pos
  have hu := (div_lt_iff₀ (by positivity : 0 < F^4)).mp (early hm)
  calc
    _ ≤ 64*m*(1/F) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h.F_one (show (0:ℝ) ≤ m*F^4 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

theorem rank_cost {L : ℝ} (hm : firstCut ρ F < m) (hL : 1/F ≤ L) :
    F ≤ (m:ℝ)*L := by
  have hf := h.F_pos
  calc
    _ = F^2*(1/F) := by field_simp
    _ ≤ _ := mul_le_mul (h.time_large hm) hL (by positivity) (Nat.cast_nonneg _)

end Times

theorem scale_times (j : Fin k) (hx : 0 ≤ x) (hF : 2 ≤ factor x k) :
    Times (scale x j) (factor x k) (exp x) := by
  refine ⟨hF,scale_ge_six j hx,?_⟩
  apply (pow_le_pow_left₀ (exp_pos _).le (scale_le_quarter j hx) 2).trans
  rw [←exp_nat_mul,exp_le_exp]
  push_cast
  linarith

/-- The quantitative statement needed for the separation count after
discarding every other bit of conditional information. -/
theorem many_values {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : G → E} {S : Finset G} {D : ℝ}
    (h : Marking S) (ht : Times ρ F R) (hvol : log ((ball S R).card:ℝ) ≤ V)
    (hV : 1 ≤ V) (hF : 8*(1+V) ≤ F) (hlog : 1200000 ≤ log F) (hD : 1 ≤ D)
    (hc : ∀ i < lastTime ρ F, firstCut ρ F < lastTime ρ F - i →
      ∀ x ∈ ball S (i:ℝ), x ∈ ball S (ρ/2) →
        Info.Credit (ball S R) S (h.prob (lastTime ρ F-i) x) (Marking.uniform S)
          (fun t => h.prob (lastTime ρ F-(i+1)) (x*t)) f (3*(ρ/F^3))
          ((D/100000)/(↑(lastTime ρ F-i):ℝ))) :
    ∃ M : Finset G, M ⊆ ball S (ρ/2) ∧ exp ((1/400000)*D*log F) ≤ (M.card:ℝ) ∧
      ∀ z ∈ M, ∀ z' ∈ M, z ≠ z' → 3*(ρ/F^3) < dist (f z) (f z') := by
  have hf := ht.F_pos
  have hr := ht.pos
  have hd : 0 < D := by linarith
  obtain ⟨ha,hb⟩ := tail_errors hV hF
  obtain ⟨M,hm,hne,hsep,hcard⟩ := h.walk_packing ht.interval ht.end_le hr.le ht.half
    ht.upper hvol ha hb (by positivity) (by positivity) hc
  refine ⟨M,hm,?_,hsep⟩
  apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))).mp
  nlinarith [mul_le_mul_of_nonneg_left ht.log_range hd.le,
    mul_le_mul hD hlog (by norm_num) hd.le]

end Vtlean.NonVN
