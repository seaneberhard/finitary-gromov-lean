/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleAnchor
public import PowerGap.UniversalTuples
public import PowerGap.SeparatedParts

/-! A good tuple has an approximate common order and a visible separation at every smaller positive power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B C : Type} [Fintype B] {H M N t r : ℕ} {ε : ℝ}

structure Good (H r : ℕ) (z : C → ℂ) : Prop where
  pos : 0 < r
  unit : ∀ i, ‖z i‖ = 1
  top : ∀ i, ‖(z i)^r - 1‖ ≤ 8/H
  earlier : ∀ j, 0 < j → j < r → ∃ i, 1/8 ≤ ‖(z i)^j - 1‖

def ratios (z : B → ℂ) (a : C) (p : C → B) : C → ℂ :=
  fun i => z (p i) * conj (z (p a))

omit [Fintype B] in
theorem ratios_unit (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) (a : C) (p : C → B) (i : C) :
    ‖ratios z a p i‖ = 1 :=
  unit_mul (unit _) (unit _)

omit [Fintype B] in
theorem ratios_power (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (a : C) (p : C → B) (i : C) (j : ℕ) :
    ‖(ratios z a p i)^j - 1‖ = ‖(z (p i))^j - (z (p a))^j‖ := by
  rw [ratios,mul_pow,← map_pow,shift (by rw [norm_pow,unit,one_pow])]

theorem tests_of_moments (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (small : ∀ j, 0 < j → j < r → ‖∑ i, (z i)^j‖ ≤ Fintype.card B / (100:ℝ)) (M : ℕ) :
    ∃ s : Fin M × Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ j : Fin M, j.val+1 < r →
        ∀ i ∈ s (j,true), ∀ l ∈ s (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖ := by
  have e (j : Fin M) : ∃ a : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(a q).card) ∧
      (j.val+1 < r → ∀ i ∈ a true, ∀ l ∈ a false,
         1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖) := by
    by_cases h : j.val+1 < r
    · obtain ⟨s,g,f⟩ := circle_parts (fun i => (z i)^(j.val+1))
        (by intro i; rw [norm_pow,unit,one_pow]) (small _ (by omega) h)
      exact ⟨s,g,fun _ => f⟩
    exact ⟨fun _ => univ,by intro; rw [card_univ]; omega,fun b => (h b).elim⟩
  choose a g f using e
  exact ⟨fun q => a q.1 q.2,fun q => g _ _,f⟩

omit [Fintype B] in
theorem Good.of_hits {a : C} {p : C → B} {z : B → ℂ} (unit : ∀ i, ‖z i‖ = 1)
    (pos : 0 < r) (size : r ≤ M) (s : Fin M × Bool → Finset B)
    (sep : ∀ j : Fin M, j.val+1 < r →
      ∀ i ∈ s (j,true), ∀ l ∈ s (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z l)^(j.val+1)‖)
    (hit : ∀ q, ∃ i, p i ∈ s q)
    (arc : ∀ i j, ‖(z (p i))^r-(z (p j))^r‖ ≤ 8/H) : Good H r (ratios z a p) := by
  refine ⟨pos,ratios_unit z unit a p,?_,?_⟩
  · intro i
    rw [ratios_power z unit]
    exact arc i a
  rintro (_|j) jp hj
  · omega
  let b : Fin M := ⟨j,by omega⟩
  obtain ⟨i,hi⟩ := hit (b,true)
  obtain ⟨l,hl⟩ := hit (b,false)
  have e : 1/4 ≤ ‖(z (p i))^(j+1)-(z (p l))^(j+1)‖ := sep b hj _ hi _ hl
  by_contra! h
  simp_rw [ratios_power z unit] at h
  have g := e.trans (norm_sub_le_norm_sub_add_norm_sub _ ((z (p a))^(j+1)) _)
  rw [norm_sub_rev ((z (p a))^(j+1))] at g
  linarith only [g,h i,h l]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
