/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscBisect

/-! The Rademacher–Menshov estimate for arbitrary coefficient energies, with an explicit weight for every phase. -/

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

theorem maximal_energy (a : n ≤ N) (l : n ≤ 2^h) {f : ℕ → ℂ} :
    ∃ A : ℕ → ℝ, Maximal N n f A ∧
      ∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*∑ j ∈ range n, ‖f j‖^2) := by
  induction h generalizing f n with
  | zero =>
    refine ⟨fun k => ‖poly n f (phase N k)‖^2,?_,?_⟩
    · intro k _ i hi
      rw [pow_zero] at l
      rcases (show i=0 ∨ i=n by omega) with rfl|rfl
      · simp [poly]
      exact le_rfl
    simpa using (parseval a f).le
  | succ h ih =>
    let u := min n (2^h)
    let v := n-u
    have un : u ≤ n := min_le_left _ _
    have uv : u+v=n := by omega
    have len : v ≤ 2^h := by unfold v u; rw [pow_succ] at l; omega
    obtain ⟨A,r,d⟩ := ih (f := f) (un.trans a) (min_le_right _ _)
    obtain ⟨B,s,e⟩ := ih (f := fun i => f (u+i)) (by omega) len
    have p : 0 < (h:ℝ)+1 := by positivity
    refine ⟨_,uv ▸ (Maximal.join p r s),?_⟩
    refine (joined_sum p d e ((parseval (un.trans a) f).le) (by positivity)).trans_eq ?_
    rw [← uv,sum_range_add,Nat.cast_succ]
    ring

end Disc

end Sketch
end BGT.Gap.Power.Rotations
