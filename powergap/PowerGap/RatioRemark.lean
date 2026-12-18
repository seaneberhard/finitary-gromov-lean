/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCertificate

/-! Changing the marking to a smaller ball works for real radii. Rounding the two word lengths down never increases the original length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {F : Type} [Group F]
  {α β c R : ℝ} {n : ℕ}

variable {r z : ℝ}

theorem mark_ball (A : Finset G) (r : ℝ) : marking (ball A r) = ball A r := by
  classical
  have inv (n : ℕ) : ∀ x ∈ (marking A)^n, x⁻¹ ∈ (marking A)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
      rw [mul_inv_rev,pow_succ']
      exact mul_mem_mul (mark_inv _ _ hv) (ih _ hu)
  refine Finset.Subset.antisymm ?_ (mark_sub _)
  intro x hx
  rcases mem_insert.mp hx with rfl|sub
  · exact one_mem_pow (mark_unit _)
  rcases mem_union.mp sub with hy|hy
  · exact hy
  obtain ⟨y,hb,rfl⟩ := mem_inv.mp hy
  exact inv _ _ hb

theorem gen_ball (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1 ≤ r) : Subgroup.closure (ball A r:Set G) = ⊤ := by
  apply top_unique
  rw [← mark_gen A top]
  apply Subgroup.closure_mono
  intro x hx
  classical
  exact ball_mono A hr (by simpa [ball] using (show x ∈ marking A from hx))

theorem remark_ball (A : Finset G) (hr : 1 ≤ r) (hz : 0 ≤ z) :
    ball (ball A r) z ⊆ ball A (r*z) := by
  classical
  change (marking (ball A r))^⌊z⌋₊ ⊆ _
  rw [mark_ball]
  unfold ball
  rw [← pow_mul]
  apply pow_subset_pow_right (mark_unit A)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have p := zero_le_one.trans hr
  exact mul_le_mul (Nat.floor_le p) (Nat.floor_le hz) (by positivity) p

def between (A : Finset G) (r R : ℝ) := log (((ball A R).card:ℝ)/(ball A r).card)

theorem remark_ratio (A : Finset G) (hr : 1 ≤ r) (hR : 0 ≤ R) :
    logRatio (ball A r) (R/r) ≤ between A r R := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have a := remark_ball A hr (div_nonneg hR p.le)
  rw [mul_div_cancel₀ _ p.ne'] at a
  rw [logRatio,mark_ball,between]
  exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card a)) (ball_pos _ _).le)

end BGT.Gap.Power.Ratio
