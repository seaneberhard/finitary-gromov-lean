/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ComplexRows

/-! On the unit circle a conjugate power cancels an ordinary power at the same index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B I : Type} [Fintype B] {W : Submodule ℝ (I → ℝ)} {z : I → B → ℂ}

structure PowerSums (W : Submodule ℝ (I → ℝ)) (z : I → B → ℂ) : Prop where
  one : (1 : I → ℝ) ∈ W
  unit : ∀ i j, ‖z i j‖ = 1
  power : ∀ j, Degree W j (fun i => ∑ b, (z i b)^j)

theorem atom_first {x : ℂ} (u : ‖x‖ = 1) {p q : ℕ} (h : q ≤ p) :
    atom p q x = x^(p-q) := by
  rw [atom,← Nat.sub_add_cancel h,pow_add,mul_assoc,← mul_pow,self u,one_pow,mul_one,
    Nat.add_sub_cancel]

theorem atom_second {x : ℂ} (u : ‖x‖ = 1) {p q : ℕ} (h : p ≤ q) :
    atom p q x = conj (x^(q-p)) := by
  rw [atom,← Nat.sub_add_cancel h,pow_add,mul_left_comm,← mul_pow,self u,one_pow,mul_one,
    Nat.add_sub_cancel,map_pow]

theorem PowerSums.atom_degree (v : PowerSums W z) (p q : ℕ) :
    Degree W (p+q) (fun i => ∑ b, atom p q (z i b)) := by
  rcases le_total q p with h|h
  · simp_rw [atom_first (v.unit _ _) h]
    exact (v.power _).mono v.one (by omega)
  simp_rw [atom_second (v.unit _ _) h,← map_sum]
  exact (v.power _).conjugate.mono v.one (by omega)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
