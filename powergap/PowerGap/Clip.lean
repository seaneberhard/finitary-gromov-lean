/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Form
public import GrowthGap.WalkTrace

/-! The clipped covariance. A trace estimate simultaneously bounds the
rank of the high spectral projection and the energy in its complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem back_diag (U : Matrix.unitaryGroup ι ℝ) (f x : ι → ℝ) :
    x ⬝ᵥ back U (diagonal f) *ᵥ x =
      ∑ i, f i * ((star (U : Matrix ι ι ℝ) *ᵥ x) i)^2 := by
  unfold back
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  have e : (U : Matrix ι ι ℝ)ᵀ = star (U : Matrix ι ι ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [e]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem back_sym (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) :
    (back U (diagonal f))ᵀ = back U (diagonal f) := by
  simp [back,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]

theorem back_len (U : Matrix.unitaryGroup ι ℝ) (f x : ι → ℝ) :
    len (back U (diagonal f) *ᵥ x)^2 =
      ∑ i, (f i * f i) * ((star (U : Matrix ι ι ℝ) *ᵥ x) i)^2 := by
  let A := back U (diagonal f)
  have eq : A * A = back U (diagonal (fun i => f i * f i)) := by
    rw [← back_change U (A*A),change_mul]
    simp only [A,change_back,diagonal_mul_diagonal]
  rw [← dot_self,dotProduct_mulVec _ (back _ _),← mulVec_transpose,back_sym,
    mulVec_mulVec,show back U (diagonal f) * back U (diagonal f) = _ from eq,dotProduct_comm,back_diag]

theorem contract_diag (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ f i) (small : ∀ i, f i ≤ 1) (x : ι → ℝ) :
    len (back U (diagonal f) *ᵥ x)^2 ≤ x ⬝ᵥ back U (diagonal f) *ᵥ x := by
  rw [back_len,back_diag]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (nonneg i) (small i)) (sq_nonneg _)

variable (V : Law (ι → ℝ)) {θ t : ℝ}

def clip (θ : ℝ) (i : ι) := min 1 (V.cov_hermitian.eigenvalues i / θ)

theorem clip_nonneg (p : 0 < θ) (i : ι) : 0 ≤ clip V θ i :=
  le_min zero_le_one (div_nonneg (V.cov_positive.eigenvalues_nonneg i) p.le)

def clipped (p : 0 < θ) : Form ι where
  A := back V.cov_hermitian.eigenvectorUnitary (diagonal (clip V θ))
  sym := back_sym _ _
  contract := contract_diag _ _ (clip_nonneg V p) (fun _ => min_le_left _ _)

theorem clipped_trace (p : 0 < θ) : (clipped V p).A.trace = ∑ i, clip V θ i := by
  change trace (back _ _) = _
  rw [← trace_change V.cov_hermitian.eigenvectorUnitary,change_back,trace_diagonal]

theorem clipped_energy (p : 0 < θ) (x : ι → ℝ) :
    θ * (clipped V p).energy x ≤ V.avg (fun v => (x ⬝ᵥ v)^2) := by
  let h := V.cov_hermitian
  have e : V.cov = back h.eigenvectorUnitary (diagonal h.eigenvalues) := by
    rw [← diag_change h,back_change]
  rw [← V.cov_form,e]
  change θ * (x ⬝ᵥ back _ (diagonal _) *ᵥ x) ≤ _
  rw [back_diag,back_diag,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,mul_comm θ]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ p).mp (min_le_right _ _)) (sq_nonneg _)

theorem clipped_rank (p : 0 < θ) (lo : θ ≤ t) {r : ℕ}
    (tr : (clipped V p).A.trace ≤ (r:ℝ)) :
    (projection V.cov_hermitian t).rank ≤ r := by
  let h := V.cov_hermitian
  let S := univ.filter (fun i => t < |h.eigenvalues i|)
  have nn (i : ι) : 0 ≤ h.eigenvalues i := V.cov_positive.eigenvalues_nonneg i
  have onS (i : ι) (hi : i ∈ S) : (1:ℝ) ≤ clip V θ i := by
    refine le_min le_rfl ((le_div_iff₀ p).mpr ?_)
    rw [one_mul]
    exact (lo.trans (mem_filter.mp hi).2.le).trans_eq (abs_of_nonneg (nn i))
  have card : (S.card:ℝ) ≤ (r:ℝ) := calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, clip V θ i := sum_le_sum onS
    _ ≤ ∑ i, clip V θ i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => clip_nonneg _ p i)
    _ ≤ _ := (clipped_trace V p).symm.le.trans tr
  refine le_trans ?_ (show S.card ≤ r by exact_mod_cast card)
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut,rank_diagonal]
  simp [S,Fintype.card_subtype]

theorem residual_laws {Q : Matrix ι ι ℝ} (id : Q*Q=Q) (st : star Q = Q) :
    (1-Q)*(1-Q)=1-Q ∧ star (1-Q) = 1-Q := by
  simp [mul_sub,sub_mul,id,st]

theorem clipped_residual (p : 0 < θ) (hi : t ≤ 2*θ) :
    let Q := projection V.cov_hermitian t
    V.avg (fun v => len ((1-Q) *ᵥ v)^2) ≤ 2*θ*(clipped V p).A.trace := by
  let h := V.cov_hermitian
  let Q := projection h t
  obtain ⟨id,st⟩ : Q*Q=Q ∧ star Q=Q := projection_laws h t
  obtain ⟨i,s⟩ := residual_laws id st
  have nn (j : ι) : 0 ≤ h.eigenvalues j := V.cov_positive.eigenvalues_nonneg j
  change V.avg (fun v => len ((1-Q) *ᵥ v)^2) ≤ _
  simp_rw [← proj_form i s]
  rw [← V.trace_cov,clipped_trace,mul_sum,← trace_change h.eigenvectorUnitary,
    change_mul,change_sub,change_one,diag_change h]
  unfold Q projection
  rw [change_back]
  simp only [trace,diag_apply,mul_diagonal,Matrix.sub_apply,one_apply_eq,
    cut,diagonal_apply_eq]
  refine sum_le_sum fun j _ => ?_
  rw [abs_of_nonneg (nn j)]
  split
  · rw [sub_self,zero_mul]
    exact mul_nonneg (by positivity) (clip_nonneg V p j)
  rename_i n
  rw [sub_zero,one_mul]
  unfold clip
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*θ)]
  refine le_min (by rw [mul_one]; exact (le_of_not_gt n).trans hi) ?_
  rw [mul_assoc,mul_div_cancel₀ _ p.ne']
  linarith [nn j]

end BGT.Gap.Power.Test
