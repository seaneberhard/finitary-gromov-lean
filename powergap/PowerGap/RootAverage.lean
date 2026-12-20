/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RootGcd
public import PowerGap.StablePowers

/-! The fourth-power score implies a square-root loss on the average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

theorem bounded_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ q ≤ M*M ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,clipped_le _ _,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

set_option exponentiation.threshold 25000000

theorem root_average (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^1100462)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (wp : 0 ≤ W k)
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1)) ≤ (L:ℝ)*((t:ℝ)^933*W k) := by
  obtain ⟨q,qp,lim,rq,div⟩ := bounded_orders (A := fun i => A (k*i)) mp step
  have bound : q ≤ t^2200924 := by
    rw [show 2200924 = 1100462+1100462 from rfl,pow_add]
    exact lim.trans (Nat.mul_le_mul ms ms)
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  calc
    _ ≤ ∑ j ∈ range L, √(q.gcd (j+1):ℝ)*((t:ℝ)*W k) := by
      refine sum_le_sum fun j hj => ?_
      have l := (mem_range.mp hj).trans_le le
      exact root_charge qp rq (local_bound A M k) (clipped_pos _ mp)
        (by simpa only [localOrder,mul_assoc] using div j l) tp wp (gain j l)
    _ ≤ (t:ℝ)^932*L*((t:ℝ)*W k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (root_gcd big qp bound L) (by positivity)
    _ = _ := by rw [show 933 = 932+1 from rfl,pow_succ _ 932]; ring

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
