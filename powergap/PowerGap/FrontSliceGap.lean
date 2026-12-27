/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWindowPair

/-! A gap above one quarter for the mean of projections. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem slice_gap {ι : Type} [Fintype ι] {val₀ : ι → ℝ}
    (gp : 0 < δ) (fit : (Fintype.card ι:ℝ)*δ ≤ 1/4)
    (nn : ∀ i, 0 ≤ val₀ i) (tr : ∑ i, val₀ i ≤ (m:ℝ)) :
    ∃ s : Finset ι, s.card ≤ 4*m ∧ Separated s val₀ δ ∧ ∀ i ∉ s, |val₀ i| ≤ 1/2 := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => val₀ i-1/4) gp
  let s : Finset ι := {i | 1/4+x < val₀ i}
  have low (i) (p : i ∉ s) : val₀ i ≤ 1/4+x :=
    le_of_not_gt (fun e => p (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (h : i ∈ s) : 1/4+x+δ ≤ val₀ i := by
    have a := (mem_filter.mp h).2
    rcases gap i with y|y <;> linarith
  refine ⟨s,?_,?_,?_⟩
  · have u : (s.card:ℝ)*(1/4) ≤ m := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i a => by linarith only [high i a,xp,gp])).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nn i)).trans tr)
    exact_mod_cast (show (s.card:ℝ) ≤ 4*m by linarith only [u])
  · intro i hi j hj
    exact le_trans (by linarith only [high i hi,low j hj] : δ ≤ val₀ i-val₀ j) (le_abs_self _)
  intro i hi
  rw [abs_of_nonneg (nn i)]
  linarith only [low _ hi,bound,fit]

end Front
end BGT.Gap.Power.Rotations
