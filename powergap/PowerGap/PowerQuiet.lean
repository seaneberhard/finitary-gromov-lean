/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BalancedTrace

/-! Balance a power average even when the initial trace is very small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical
namespace Spectrum
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000


theorem quiet_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M)
    (ms : M ≤ t^811762) (le : L ≤ M)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ i ≤ M*M, ∀ j < i, A (1*i) → A (1*j) → A (1*(i-j)))
    (gain : ∀ j, 0 < j → j ≤ M → quality A W M j ≤ (t:ℝ)^3) :
    ∑ j ∈ range L, W (1*(j+1))^2 ≤ (t:ℝ)^315 := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (1*i)) mp step
  have hm : 0 < (M:ℝ) := by exact_mod_cast mp
  let a := (t:ℝ)^2 / M
  have ap : 0 ≤ a := by unfold a; positivity
  have e : (localOrder A M 1:ℝ)*(t*a) = (t:ℝ)^3 := by
    rw [initial_order clear]
    unfold a
    field_simp
  have m : (M:ℝ)*((t:ℝ)^313*a) = (t:ℝ)^315 := by
    unfold a
    rw [mul_left_comm,← mul_div_assoc,mul_div_cancel_left₀ _ hm.ne',← pow_add]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (by positivity)).trans_eq m)
  refine weighted_total (S := fun j => localOrder A M (1*(j+1))) big scale qp rq
    (local_bound A M 1) ((local_bound A M 1).trans ms) ap
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  intro j hj
  change quality A W M (1*(j+1)) ≤ (localOrder A M 1:ℝ)*(t*a)
  rw [e,one_mul]
  exact gain _ (by omega) ((mem_range.mp hj).trans_le le)

theorem loud_quality (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^811761)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j) :
    ∃ k, 0 < k ∧ k ≤ M^811762 ∧ quality A W M 1 ≤ quality A W M k ∧
      (t:ℝ)^3 ≤ quality A W M k ∧
      ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k := by
  obtain ⟨j,h,d,m⟩ := high
  obtain ⟨i,b,f⟩ := exists_max_image (Icc 1 M) (quality A W M)
    ⟨j,mem_Icc.mpr ⟨h,d⟩⟩
  obtain ⟨ip,im⟩ := mem_Icc.mp b
  let g := fun r => quality A W M (i*r)
  have tp : (1:ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have good : (t:ℝ)^3 ≤ g 1 := by
    unfold g
    rw [mul_one]
    exact m.trans (f j (mem_Icc.mpr ⟨h,d⟩))
  have cap (k : ℕ) : g k ≤ (t:ℝ)^811761 :=
    (quality_le _ _ _ _ (unit _).1 (unit _).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,l,z⟩ := local_maximum (by omega : 2 ≤ t) mp
    ((one_lt_pow₀ tp (by decide : (3:ℕ) ≠ 0)).trans_le good) cap
  refine ⟨i*k,Nat.mul_pos ip kp,(Nat.mul_le_mul im km).trans_eq (pow_succ' _ _).symm,?_,
    good.trans l,fun a q => ?_⟩
  · have v := f 1 (mem_Icc.mpr ⟨le_rfl,mp⟩)
    unfold g at l
    rw [mul_one] at l
    exact v.trans l
  rw [mul_assoc]
  exact z a q

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
