/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderProduct

/-! The real part of the permutation average is a bounded short-order detector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H t : ℕ} {a ε : ℝ}
  {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

def average (B : Type) [Fintype B] [DecidableEq B] (g : Equiv.Perm B → ℂ) :=
  (Fintype.card (Equiv.Perm B):ℂ)⁻¹ * ∑ σ, g σ

omit [Nonempty B] in
theorem average_one (g : Equiv.Perm B → ℂ) (h : ∀ σ, g σ = 1) : average B g = 1 := by
  have e : 0 < Fintype.card (Equiv.Perm B) := Fintype.card_pos
  simp [average,h,e.ne']

omit [Nonempty B] in
theorem average_abs (g : Equiv.Perm B → ℂ) {b : ℝ} (h : ∀ σ, ‖g σ‖ ≤ b) :
    |(average B g).re| ≤ b := by
  have e : 0 < Fintype.card (Equiv.Perm B) := Fintype.card_pos
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [average,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ (fun σ _ => h σ)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

variable (f : Interpolator M m H (weight N) (Fin (width t)))
  (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t))

def detector (z : B → ℂ) : ℝ := (average B (fun σ => trial f p i (z ∘ σ))).re

omit [Nonempty B] in
theorem detector_one : detector f p i 1 = 1 := by
  change (average B (fun _ => trial f p i 1)).re = 1
  rw [average_one _ (fun _ => trial_one f p i),Complex.one_re]

omit [Nonempty B] in
theorem detector_bound (np : 0 < N) (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) :
    |detector f p i z| ≤ 2 :=
  average_abs _ (fun σ => trial_bound f p i np (z ∘ σ) (fun _ => unit _))

theorem detector_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2) (hp : 0 < H)
    (u : Adequate (Fin M × Bool) p) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M)
    {z : B → ℂ} (mom : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1)
    (room : weight N * (m * (width t * (((128*M:ℕ):ℝ)*(32/H)))) ≤ a) :
    |detector f p i z| ≤ a^N :=
  average_abs _ (fun σ => trial_small f p i np ap ah hp u lo hi (mom.perm σ) low room)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
