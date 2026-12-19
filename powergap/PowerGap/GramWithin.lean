/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramShorten
public import PowerGap.GramRepeat

/-! Internal contractions reduce to the purity of a compressed array by Cauchy–Schwarz. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [DecidableEq D] in
theorem within_trace (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) (w : s ⊕ s → D) :
    traceAt M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T)) w =
      pair (shorten hi hj M T) T
        (twoFront D hi hj (w ∘ Sum.inl)).2 (w ∘ Sum.inr) := by
  simp only [traceAt,mirror,(mirrorL _ _ _).1,(mirrorL _ _ _).2,front_update hi hj,
    pair,shorten,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset A))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [DecidableEq D] in
theorem within_energy [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (s → D) → A → ℝ) (M : D → D → ℝ) :
    energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (mirror (pair T T))) =
      area (pair (shorten hi hj M T) T) := by
  let e := (Equiv.sumArrowEquivProdArrow (↥s) (↥s) D).trans
    ((Equiv.prodCongr (twoFront D hi hj) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  exact compress_area (e := e) _ (fun w => congrArg (fun x : ℝ => x/Fintype.card D)
    (within_trace hi hj T M w))

theorem within_charge [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) :
    mass (shorten hi hj M (table q s T)) =
      pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) :=
  (duplicate (twoBack D hi hj) _ _ (fun x b a z => cut_shorten hi hj q T M x a b z)).symm

theorem within [Nonempty D] (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (q : Finset D) (M : D → D → ℝ) (z : ℝ) :
    2*z*energy (compress M (.inl ⟨i,hi⟩) (.inl ⟨j,(mem_erase.mp hj).2⟩) (doubled q s T)) ≤
      pureCut q s T + z^2*pureCut q ((s.erase i).erase j) (compress (clipped q M) i j T) := by
  let W := table q s T
  let G := shorten hi hj M W
  have g : area (pair G W) = area (pair W G) := by
    rw [pair_area,pair_area W G]
    simp only [mul_comm (pair (flip G) (flip G) _ _)]
  rw [doubled,within_energy hi hj,← within_charge hi hj,g]
  exact gram_amgm _ _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
