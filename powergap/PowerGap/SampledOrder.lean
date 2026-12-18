/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderTuple

/-! A single deterministic choice of index tuples detects every admissible order and spectral list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] [Nonempty B] {H M N t r : ℕ} {ε : ℝ}

structure Moments (z : B → ℂ) (H r : ℕ) (ε : ℝ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  small : ∀ j, 0 < j → j < r → ‖∑ i, (z i)^j‖ ≤ Fintype.card B / (100:ℝ)
  high : ∀ j < H, Fintype.card B - ‖∑ i, ((z i)^r)^j‖ ≤ Fintype.card B * ε^2

theorem sampled_order {p : Fin (8*N) → Fin (width t) → B}
    (u : Adequate (Fin M × Bool) p) (a : Fin (width t))
    (pos : 0 < H) (rp : 0 < r) (size : r ≤ M)
    {z : B → ℂ} (m : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1) :
    ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
      ∀ v ∈ U, Good H r (ratios z a (p v)) := by
  obtain ⟨s,tiny,arc⟩ := adequate_arc (fun i => (z i)^r)
    (fun i => by rw [norm_pow,m.unit,one_pow]) pos m.high low
  obtain ⟨l,large,e⟩ := tests_of_moments z m.unit m.small M
  obtain ⟨U,hu,g⟩ := u s l tiny large
  refine ⟨U,hu,?_⟩
  intro v hv
  obtain ⟨free,hit⟩ := g v hv
  exact Good.of_hits m.unit rp size l e hit (fun i j => arc _ (free i) _ (free j))

omit [Nonempty B] in
theorem Moments.perm {z : B → ℂ} (m : Moments z H r ε) (σ : Equiv.Perm B) :
    Moments (z ∘ σ) H r ε := by
  refine ⟨fun _ => m.unit _,?_,?_⟩
  · intro j jp hj
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => (z i)^j)]
    exact m.small _ jp hj
  intro j hj
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => ((z i)^r)^j)]
  exact m.high j hj

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
