/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRadial

/-! Additive upper bounds on the total weight of exceptional phases permit simultaneous estimates on an entire radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def Charge (N : ℕ) (c : ℝ) (P : ℂ → Prop) :=
  ∃ A : ℕ → ℝ, (∑ k ∈ range N, A k ≤ c) ∧
    ∀ k ∈ range N, 0 ≤ A k ∧ (A k ≤ 1 → ∀ z, OnRadius (phase N k) z → P z)

variable {P Q : ℂ → Prop} {c a : ℝ}

theorem Charge.mono (p : Charge N c P) (h : c ≤ a) (v : ∀ z, P z → Q z) : Charge N a Q := by
  obtain ⟨A,b,u⟩ := p
  exact ⟨A,b.trans h,fun k hk => ⟨(u k hk).1,fun w z r => v z ((u k hk).2 w z r)⟩⟩

theorem Charge.and (p : Charge N c P) (q : Charge N a Q) :
    Charge N (c+a) (fun z => P z ∧ Q z) := by
  obtain ⟨A,b,u⟩ := p
  obtain ⟨B,d,v⟩ := q
  refine ⟨fun k => A k+B k,by rw [sum_add_distrib];exact add_le_add b d,fun k hk => ?_⟩
  obtain ⟨x,r⟩ := u k hk
  obtain ⟨y,s⟩ := v k hk
  exact ⟨add_nonneg x y,fun w z h =>
    ⟨r ((le_add_of_nonneg_right y).trans w) z h,s ((le_add_of_nonneg_left x).trans w) z h⟩⟩

theorem sum_charge {ι : Type} (s : Finset ι) {f : ι → ℝ} {R : ι → ℂ → Prop}
    (p : ∀ i, Charge N (f i) (R i)) :
    Charge N (∑ i ∈ s, f i) (fun z => ∀ i ∈ s, R i z) := by
  unfold Charge at p
  choose A b u using p
  refine ⟨fun k => ∑ i ∈ s, A i k,?_,?_⟩
  · rw [sum_comm]
    exact sum_le_sum fun i _ => b i
  intro k hk
  have pos (i : ι) (_ : i ∈ s) := (u i k hk).1
  refine ⟨sum_nonneg pos,fun w z hz i hi => ?_⟩
  exact (u i k hk).2 ((single_le_sum pos hi).trans w) z hz

theorem four_charge {R : Fin 4 → ℂ → Prop} (p : ∀ i, Charge N c (R i)) :
    Charge N (4*c) (fun z => ∀ i, R i z) := by
  simpa using sum_charge univ (f := fun _ => c) p

theorem row_charge {R : ℕ → ℂ → Prop} (u : 0 ≤ c)
    (p : ∀ i, Charge N (c*(1/2)^i) (R i)) (d : ℕ) :
    Charge N (2*c) (fun z => ∀ i ≤ d, R i z) := by
  refine (sum_charge (range (d+1)) p).mono ?_ (fun z v i hi => v i (mem_range.mpr (by omega)))
  rw [← mul_sum,mul_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ u
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ) - 1 < 0)]
  linarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (d+1)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
