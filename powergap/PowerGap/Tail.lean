/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Clip

/-! A small tail for the triangular average implies a small tail for the
original generators. The triangular weights vanish near the terminal time.
Splitting at distance h from the endpoint costs 2h in the unweighted sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N h l : ℕ} {A δ t θ : ℝ}

theorem triangular_tail (a : ℕ → ℝ) (nn : ∀ j, 0 ≤ a j)
    (cap : ∀ j, a j ≤ 2) (h₀ : h ≤ l) :
    (h:ℝ) * (∑ j ∈ range l, a (j+1)) ≤
      (∑ i ∈ range l, ∑ j ∈ range (i+1), a j) + h * (2*(h:ℝ)) := by
  let F (i : ℕ) := ∑ j ∈ range (i+1), a j
  have mono : Monotone F := fun i j le =>
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => nn j
  have low : (h:ℝ) * F (l-h) ≤ ∑ i ∈ range l, F i := by
    have e : l = (l-h)+h := by omega
    conv_rhs => rw [e,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun j _ => nn j) ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range h) (fun i _ => mono (Nat.le_add_right (l-h) i))
  have high : F l ≤ F (l-h) + 2*(h:ℝ) := by
    unfold F
    conv_lhs => rw [show l+1 = l-h+1+h by omega,sum_range_add]
    refine add_le_add le_rfl ?_
    rw [mul_comm 2]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range h) (fun i _ => cap (l-h+1+i))
  have z : (∑ j ∈ range l, a (j+1)) ≤ F l := by
    unfold F
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (nn 0)
  exact (mul_le_mul_of_nonneg_left (z.trans high) (Nat.cast_nonneg h)).trans
    ((mul_add _ _ _).le.trans (add_le_add_left low _))

theorem residual_minimal (V : Law (ι → ℝ)) (t : ℝ) (σ : Equiv.Perm ι) :
    let Q := projection V.cov_hermitian t
    V.avg (fun v => len ((1-Q) *ᵥ v)^2) ≤
      V.avg (fun v => len ((1-Q) *ᵥ (shift σ *ᵥ v))^2) := by
  let Q := projection V.cov_hermitian t
  obtain ⟨id,st⟩ : Q*Q=Q ∧ star Q=Q := projection_laws _ _
  have e (v : ι → ℝ) : len ((1-Q) *ᵥ v)^2 = len v^2 - len (Q *ᵥ v)^2 := by
    linarith only [len_one_sub id st v]
  dsimp only
  change V.avg (fun v => len ((1-Q) *ᵥ v)^2) ≤
    V.avg (fun v => len ((1-Q) *ᵥ (shift σ *ᵥ v))^2)
  simp_rw [e,moved_len,V.sub]
  exact sub_le_sub_left (V.projected_maximal t σ) _

variable (O : Orbit P ι N A δ)

theorem letter_tail (hl : l ≤ 2*N) (h₀ : h ≤ l) (t : ℝ) :
    let V := O.triangle P l
    let Q := projection V.cov_hermitian t
    (h:ℝ) * (l * P.avg (fun s => len ((1-Q) *ᵥ O.b s)^2)) ≤
      2*(l:ℝ)^2*V.avg (fun v => len ((1-Q) *ᵥ v)^2) + h*(2*(h:ℝ)) := by
  let V := O.triangle P l
  let Q := projection V.cov_hermitian t
  let f := fun v => len ((1-Q) *ᵥ v)^2
  have z : f 0 = 0 := by simp [f]
  have b := P.ge fun s _ => residual_minimal V t (O.act s)
  have v : 2*(l:ℝ)^2*(V.avg f - P.avg (fun s => V.avg (fun w => f (O.U s *ᵥ w)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr b)
  unfold V at v
  rw [O.triangle_telescope P.dominated_self hl z,sub_nonpos] at v
  have u (j : ℕ) : (O.marked P j).avg f ≤ 2 := by
    obtain ⟨id,st⟩ : Q*Q=Q ∧ star Q=Q := projection_laws _ _
    obtain ⟨i,s⟩ := residual_laws id st
    exact ((O.marked P j).mono (fun w _ =>
      pow_le_pow_left₀ (len_nn _) (len_proj i s w) 2)).trans (O.marked_energy P.dominated_self j)
  have r := triangular_tail (fun j => (O.marked P j).avg f)
    (fun j => (O.marked P j).ge (fun _ _ => sq_nonneg _)) u h₀
  rw [← O.triangle_avg P l z] at r
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg h)).trans r

end BGT.Gap.Power.Test
