/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PeakProduct

/-! A second moment criterion for spectral spread, uniform in the center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

variable [Fintype A] {v c : ℝ}

theorem sparse_distance (z : A → ℝ) (p : 0 ≤ v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u)
    (few : 512*(univ.filter fun i => u ≤ |z i-c|).card ≤ Fintype.card A) :
    ∑ i, |z i-c| ≤ (Fintype.card A:ℝ)*(u+(v+|c|)/16) := by
  let t := univ.filter fun i => u ≤ |z i-c|
  let d := (Fintype.card A:ℝ)
  have a : ∑ i ∈ t, |z i-c|^2 ≤ 2*d*(v^2+|c|^2) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => sq_nonneg _)).trans ?_
    have w := sum_le_sum (s := (univ : Finset A))
      (fun i _ => show |z i-c|^2 ≤ 2*(z i)^2 + 2*c^2 by
        rw [sq_abs]
        nlinarith [sq_nonneg (z i+c)])
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at w
    rw [sq_abs]
    unfold d
    linarith only [w,second]
  have h : (t.card:ℝ)*512 ≤ d := by
    rw [mul_comm]
    unfold d t
    exact_mod_cast few
  have e := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun i => |z i-c|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at e
  have f : ∑ i ∈ t, |z i-c| ≤ d*((v+|c|)/16) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have w : (t.card:ℝ) ≤ d/512 := by linarith
    apply e.trans
    apply (mul_le_mul w a (by positivity) (by positivity)).trans
    have q : v^2+|c|^2 ≤ (v+|c|)^2 := by nlinarith [mul_nonneg p (abs_nonneg c)]
    nlinarith only [mul_le_mul_of_nonneg_left q (sq_nonneg d)]
  have g : ∑ i, |z i-c| ≤ ∑ i, (u + if i ∈ t then |z i-c| else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with e
    · exact le_add_of_nonneg_left nn
    · have w : ¬ u ≤ |z i-c| := fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa using (not_le.mp w).le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter] at g
  simp only [filter_mem_eq_inter,univ_inter] at g
  unfold d at f
  linarith only [g,f]

theorem many_distances [Nonempty A] (z : A → ℝ) (p : 0 < v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u) (lo : 100*u ≤ v)
    (test : (Fintype.card A:ℝ) * (v/3-|c|/100) ≤ ∑ i, |z i-c|) :
    Fintype.card A < 512*(univ.filter fun i => u ≤ |z i-c|).card := by
  by_contra! f
  have e := sparse_distance z p.le second u c nn f
  have y : ∑ i, |z i| ≤ (Fintype.card A:ℝ)*v := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A)
      (fun _ => (1:ℝ)) (fun i => |z i|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,sq_abs] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left second (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
  have g := sum_le_sum (s := (univ : Finset A)) fun i _ =>
    show |c| ≤ |z i-c|+|z i| by
      simpa [abs_sub_comm,add_comm] using abs_sub_le c (z i) 0
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib] at g
  have d : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  linarith only [e,y,g,test,mul_le_mul_of_nonneg_left lo d.le,mul_pos d p]

end Sketch
end BGT.Gap.Power.Rotations
