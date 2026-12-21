/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeRamsey
public import PowerGap.ProjectionRows

/-! A large mean forces a large family with *all* distinct inner products positive at the mean-square scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct InnerProductSpace
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset I} {x : I → E} {v : E} {R N : ℕ}

theorem projection_limit (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (proj : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (low : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫ ≤ ‖v‖^2/8) :
    ‖v‖^2 * s.card ≤ 8 := by
  have lower := projected_mean x (fun _ => (1:ℝ)) v s proj
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at lower
  have upper (i : I) (hi : i ∈ s) :
      ∑ j ∈ s, ⟪x i,x j⟫ ≤ (s.card:ℝ)*(‖v‖^2/8)+1 := by
    have b := sum_le_sum (s := s) (f := fun j => ⟪x i,x j⟫)
      (g := fun j => ‖v‖^2/8 + if i = j then 1 else 0) (by
        intro j hj
        split_ifs with h
        · subst j
          rw [real_inner_self_eq_norm_sq,unit i hi,one_pow]
          exact le_add_of_nonneg_left (by positivity)
        rw [add_zero]
        exact low i hi j hj h)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi] using b
  have h := lower.trans (sum_le_sum upper)
  rw [sum_const,nsmul_eq_mul] at h
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.card_pos : 0 < (s.card:ℝ))
  linarith only [h]

theorem rich_clique (ne : s.Nonempty) (pos : 0 < N)
    (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : 8*(N:ℝ)⁻¹ < ‖v‖^2)
    (large : N*(N*(R+1)^N) ≤ s.card) :
    ∃ u ⊆ s, R < u.card ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫ := by
  obtain ⟨_,_,w,sub,_,size,proj⟩ := projection_row ne pos unit avg (by linarith only [eps])
  by_contra! bad
  have bound : ∀ b ⊆ w, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫) → b.card ≤ R := by
    intro b h k
    by_contra! lt
    obtain ⟨i,hi,j,hj,ne,le⟩ := bad b (h.trans sub) lt
    exact le.not_gt (k i hi j hj ne)
  have big : (R+1)^N ≤ w.card := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (large.trans size) pos) pos
  obtain ⟨u,h,e,g⟩ := ramsey_small (H := fun i j => ⟪x i,x j⟫)
    (fun _ _ => real_inner_comm _ _) bound big
  have k := projection_limit (x := x) (v := v)
    (fun i hi => unit i (sub (h hi))) (fun i hi => (proj i (h hi)).1) g
  rw [e] at k
  rw [← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr pos)] at eps
  exact eps.not_ge k

end Sketch
end BGT.Gap.Power.Rotations
