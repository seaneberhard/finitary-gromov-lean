/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PermutationIdentity
public import PowerGap.PowerSums
public import PowerGap.ProductDegree

/-! Symmetrization gives no additional degree. Removing one label produces one power sum and a correction for each possible collision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B I : Type} [Fintype B] [DecidableEq B] {W : Submodule ℝ (I → ℝ)}
  {z : I → B → ℂ} {n : ℕ}

theorem PowerSums.symmetric (v : PowerSums W z) (s : Finset B) (p q : B → ℕ) :
    Degree W (length s p q) (fun i => symmetricSum s p q (z i)) := by
  induction s using Finset.induction_on generalizing p q with
  | empty =>
    simp only [symmetricSum,length,monomial,prod_empty,sum_empty]
    exact Degree.const _
  | @insert a s ha ih =>
    have cp : ((sᶜ).card:ℂ) ≠ 0 := by
      have g := card_pos.mpr (show (sᶜ).Nonempty from ⟨a,mem_compl.mpr ha⟩)
      exact_mod_cast g.ne'
    apply Degree.cancel (c := ((sᶜ).card:ℂ)) _ cp
    simp_rw [symmetric_identity ha]
    apply Degree.sub
    · have e : length (insert a s) p q = (p a+q a) + length s p q := sum_insert ha
      rw [e]
      exact (v.atom_degree _ _).mul (ih p q)
    apply Degree.sum s (fun b i => ∑ σ : Equiv.Perm B,
      atom (p a) (q a) (z i (σ b)) * monomial s p q (z i ∘ σ))
    intro b hb
    have g := ih (augment p a b) (augment q a b)
    rw [merge_cost ha hb] at g
    simpa only [symmetricSum,merge_atom hb,Function.comp_apply] using g

theorem PowerSums.word (v : PowerSums W z) {f : (B → ℂ) → ℂ} (h : Word n f) :
    Degree W n (fun i => ∑ σ : Equiv.Perm B, f (z i ∘ σ)) := by
  induction h with
  | basic p q l => exact (v.symmetric univ p q).mono v.one l
  | scale c _ ih =>
    simp_rw [← mul_sum]
    exact ih.scale c
  | add _ _ a b =>
    simp_rw [sum_add_distrib]
    exact a.add b

theorem PowerSums.averaged (v : PowerSums W z) {f : (B → ℂ) → ℂ} (h : Word n f) :
    Degree W n (fun i => average B (fun σ => f (z i ∘ σ))) :=
  (v.word h).scale _

theorem detector_degree {N t M m H : ℕ}
    (f : Interpolator M m H (weight N) (Fin (width t)))
    (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t)) (v : PowerSums W z) :
    (fun j => detector f p i (z j)) ∈ W^(orderDegree N t M m) :=
  (v.averaged (trial_degree f p i)).re

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
