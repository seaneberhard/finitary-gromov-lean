/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdaptiveCount

/-! A basis average suffices on the input side. Discarding at most b/16 of its directions leaves one retaining b/24 of the current family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} [Fintype I] {M : Finset I}

theorem avoid_exception {f : I → ℝ} {A : ℝ} (p : 0 < ε) (a : 0 < A) (n : 0 < Fintype.card I)
    (small : (M.card:ℝ) ≤ (Fintype.card I:ℝ)*(ε/16)) (top : ∀ i, f i ≤ A)
    (high : (Fintype.card I:ℝ)*(ε/2)*A ≤ ∑ i, f i) :
    ∃ i ∉ M, A*(3*ε/8) ≤ f i := by
  classical
  by_contra! h
  have y : ∑ i, f i ≤ ∑ i, (A*(3*ε/8)+(if i ∈ M then (1:ℝ) else 0)*A) := by
    apply sum_le_sum
    intro i _
    split
    · rw [one_mul]
      exact (top i).trans (le_add_of_nonneg_left (by positivity))
    next r => rw [zero_mul,add_zero]; exact (h i r).le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,sum_boole,
    filter_mem_eq_inter,univ_inter] at y
  have g : (0:ℝ) < Fintype.card I := by exact_mod_cast n
  linarith only [high,y,mul_le_mul_of_nonneg_right small a.le,mul_pos (mul_pos g p) a]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem basis_test_le (L : F →ₗᵢ[ℝ] E) (x : F) (p : ‖x‖ = 1) (V : Rot E) :
    ⟪V (L x),L x⟫ ≤ 1 := by
  have a := norm_inner_le_norm (𝕜 := ℝ) (V (L x)) (L x)
  rw [Real.norm_eq_abs,V.norm_map,L.norm_map,p,one_mul] at a
  exact (le_abs_self _).trans a

theorem basis_total [Nontrivial F] (c : OrthonormalBasis I ℝ F)
    (high : ∀ V ∈ a, ε/2 ≤ partTrace L V) :
    (Fintype.card I:ℝ)*(ε/2)*(a.card:ℝ) ≤ ∑ i, ∑ V ∈ a, ⟪V (L (c i)),L (c i)⟫ := by
  rw [sum_comm,mul_comm _ (a.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro V hv
  have h := high V hv
  rw [partTrace,tau_eq,le_inv_mul_iff₀ dR_pos,realTr_basis c,dR,finrank_eq_card_basis c.toBasis] at h
  simpa only [restrictOp_inner] using h

theorem basis_pick [Nontrivial F] (p : 0 < ε) (c : OrthonormalBasis I ℝ F)
    (small : (M.card:ℝ) ≤ dR F*(ε/16)) (ne : a.Nonempty)
    (high : ∀ V ∈ a, ε/2 ≤ partTrace L V) :
    ∃ i ∉ M, (a.card:ℝ)*(3*ε/8) ≤ ∑ V ∈ a, ⟪V (L (c i)),L (c i)⟫ := by
  have n : 0 < Fintype.card I := by
    rw [← finrank_eq_card_basis c.toBasis]
    exact finrank_pos
  rw [dR,finrank_eq_card_basis c.toBasis] at small
  refine avoid_exception p (by exact_mod_cast card_pos.mpr ne) n small ?_ (basis_total c high)
  intro i
  exact (sum_le_sum (s := a) (fun V _ =>
    basis_test_le L (c i) (c.orthonormal.norm_eq_one i) V)).trans_eq (by simp)

theorem basis_price (big : 6000001 ≤ t) {m n : ℕ}
    (a : (m:ℝ)*(3*testBias t/8-testBias t/3) ≤ n) : m ≤ testFactor t*n := by
  have h : (m:ℝ)*(testBias t/24) ≤ n := by linarith only [a]
  rw [testBias,invPower,← mul_div_assoc,← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 24),
    div_le_iff₀ (power_pos big _)] at h
  have w : 24*power t 6425 ≤ tower t 280730 :=
    (power_gain big (by decide : 6425 < 6426) (by norm_num : (24:ℝ) ≤ 6000001)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  have b : (m:ℝ) ≤ tower t 280730*n := by
    linarith only [h,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg n)]
  unfold tower at b
  unfold testFactor
  exact_mod_cast b

theorem basis_success [Nontrivial F] (big : 6000001 ≤ t) (c : OrthonormalBasis I ℝ F)
    (small : (M.card:ℝ) ≤ dR F*(testBias t/16)) (ne : a.Nonempty)
    (high : ∀ V ∈ a, testBias t/2 ≤ partTrace L V) :
    ∃ i ∉ M, ∃ b ⊆ a, a.card ≤ testFactor t*b.card ∧ ∀ V ∈ b, Kept t L (c i) V := by
  have p := test_bias_pos big
  obtain ⟨i,m,s⟩ := basis_pick p c small ne high
  obtain ⟨b,k,r,h⟩ := many_above (s := a)
    (fun V _ => basis_test_le L (c i) (c.orthonormal.norm_eq_one i) V)
    (show 0 ≤ testBias t/3 by positivity) s
  exact ⟨i,m,b,k,basis_price big r,h⟩

end Sketch
end BGT.Gap.Power.Rotations
