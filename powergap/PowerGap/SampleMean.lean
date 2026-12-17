/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MultiCut

/-! A deterministic choice of sign lists with a dimension-independent variance bound when all the two-slot reductions have low purity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β θ : ℝ}

theorem partial_bound (n : ℕ) (p : 0 ≤ β) (s : β ≤ 1/2) :
    ∑ k ∈ range n, β^k ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith only [mul_le_mul_of_nonneg_right ih p,s]

theorem due_total (n : ℕ) (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) (θ : ℝ) :
    ∑ k ∈ range (n+1), n.choose k • due β θ k ≤
      (n:ℝ)*β*θ + 2*((n:ℝ)*β)^2 := by
  cases n with
  | zero => simp [due]
  | succ m =>
    let n := m+1
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1) • due β θ (k+1+1) ≤ ((n:ℝ)*β)^2*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,show due β θ (k+1+1) = β^(k+1+1) from by simp [due],
        ← pow_add,show 2+k = k+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (sq_nonneg _))
    rw [sum_range_succ',sum_range_succ']
    rw [show due β θ 0 = 0 by simp [due],smul_zero,add_zero,
      show due β θ (0+1) = β*θ by simp [due],nsmul_eq_mul,
      show (m+1).choose (0+1) = m+1 by simp]
    unfold n at b
    linarith only [b]

def sampled {M : Type} [Fintype M] (u : I → Table M D) (v : (I → D) → E) :=
  mix (weight u) (pairs v)

def raw {X : Type} [Fintype X] (v : X → E) := ∑ x, TensorProduct.tmul ℝ (v x) (v x)

theorem raw_mix {X : Type} [Fintype X] [DecidableEq X] (v : X → E) :
    raw v = mix (fun p : X × X => diag p.1 p.2) (pairs v) := by
  simp [raw,mix,Fintype.sum_prod_type,pairs,diag,ite_smul]

theorem sampled_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤
      ↑(Fintype.card I)*(2 / Fintype.card M)*θ + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^2 := by
  obtain ⟨u,a⟩ := mean_witness fun u : I → Table M D => ‖sampled u v - raw v‖^2
  refine ⟨u,a.trans ?_⟩
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let f := due (2 / Fintype.card M : ℝ) θ
  have b (s : Finset I) (h : s ∈ univ.powerset.erase ∅) :
      quad (piece M s) (pairs v) ≤ f s.card :=
    piece_bound _ norm small s (mem_erase.mp h).1
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,due],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact due_total _ (by positivity) fit θ

end Sketch
end BGT.Gap.Power.Rotations
