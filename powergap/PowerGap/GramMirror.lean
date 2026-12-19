/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBessel
public import PowerGap.GramCut

/-! Use two copies of the selected slots to index a projected reduced matrix. -/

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

def mirror (R : (I → D) → (I → D) → ℝ) (x : I ⊕ I → D) :=
  R (x ∘ Sum.inl) (x ∘ Sum.inr)

omit [DecidableEq D] in
theorem mirror_energy (R : (I → D) → (I → D) → ℝ) :
    energy (mirror R) = area R := by
  rw [← gram_area]
  exact energy_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ (fun _ => rfl)

def doubled (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :=
  mirror (pair (table q s T) (table q s T))

theorem purity_eq_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T = energy (doubled q s T) :=
  (mirror_energy _).symm

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorL (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inl i) a) ∘ Sum.inl = update (x ∘ Sum.inl) i a ∧
    (update x (.inl i) a) ∘ Sum.inr = x ∘ Sum.inr := by
  constructor
  · funext j; by_cases h : j=i <;> simp [h]
  funext j; simp

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem mirrorR (x : I ⊕ I → D) (a : D) (i : I) :
    (update x (.inr i) a) ∘ Sum.inl = x ∘ Sum.inl ∧
    (update x (.inr i) a) ∘ Sum.inr = update (x ∘ Sum.inr) i a := by
  constructor
  · funext j; simp
  funext j; by_cases h : j=i <;> simp [h]

omit [DecidableEq D] in
theorem compress_area [Nonempty D] {e : Z ≃ (D × D) × (A × B)}
    {S : Z → ℝ} (G : A → B → ℝ)
    (z : ∀ x : Z, S x = G (e x).2.1 (e x).2.2 / Fintype.card D) :
    energy S = area G := by
  rw [energy,← e.symm.sum_comp]
  simp only [z,Equiv.apply_symm_apply,Fintype.sum_prod_type,div_pow,← sum_div,
    sum_const,card_univ,nsmul_eq_mul]
  unfold area energy
  field_simp
  rw [Fintype.card_prod,Nat.cast_mul,sq,mul_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
