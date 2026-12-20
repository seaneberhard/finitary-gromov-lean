/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakLength

/-! One finite distribution covers every admissible exponential tilt. The comparison includes the precision and the additive slack separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

variable [Finite I]

variable {law : Law F}

def dust (big : 6000001 ≤ t) (k : ℕ) := slack big k 100 * (tower t 2400000)⁻¹

structure WeakLaw (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (law : Law F) : Prop where
  index : k*t^280668 < t^300000
  one : 1 ∈ P
  symmetric : ∀ X ∈ P, X⁻¹ ∈ P
  short : ∃ q, Allowed big k q ∧ law.Short P q
  compares : law.Compares P ((weak big).δ k) (slack big k 100) (dust big k)

omit [DecidableEq (Rot F)] in
theorem WeakFamily.index (a : WeakFamily big k u B) : k*t^280668 < t^300000 :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_left
    ((pow_pos (by omega : 0 < t) _).trans_le a.rank)) a.room

omit [DecidableEq (Rot F)] in
theorem WeakFamily.ne (a : WeakFamily big k u B) : u.Nonempty :=
  card_pos.mp ((by positivity : 0 < (2:ℕ)^(finrank ℝ F*t^293598)).trans_le
    (a.size.trans (cost_le_card _ _ _)))

theorem WeakFamily.make_law (a : WeakFamily big k u B) :
    ∃ μ : Law F, WeakLaw big k (relatives u B) μ := by
  have p := slack_pos big k 100
  obtain ⟨j,low,high⟩ := integral_step p (weak_tiny _ _ a.index (by decide))
  obtain ⟨μ,short,test⟩ := short_law (a := t^2400000) (l := t^19515)
    (relatives u B) p (weak_delta big k) (weak_box big k) low le_rfl
  have z := weak_allowed big k (weak_error big k ((Nat.le_add_right _ _).trans a.room) high)
  obtain ⟨i,h⟩ := a.ne
  refine ⟨μ,a.index,?_,?_,⟨_,z,short⟩,test⟩
  · exact mem_image.mpr ⟨(i,i),mem_product.mpr ⟨h,h⟩,inv_mul_cancel _⟩
  · intro X e
    obtain ⟨v,hv,w,hw,rfl⟩ := unpack e
    exact mem_image.mpr ⟨(w,v),mem_product.mpr ⟨hw,hv⟩,by simp⟩

omit [FiniteDimensional ℝ F] in
theorem WeakLaw.words (a : WeakLaw big k P law) :
    ∃ q, Allowed big k q ∧ ∀ i ∈ law.atoms, i.2 ∈ P^q := by
  obtain ⟨q,r,z⟩ := a.short
  refine ⟨q,r,?_⟩
  intro i h
  obtain ⟨l,e⟩ := mem_marks.mp (z h)
  exact pow_subset_pow_right a.one l e

end Sketch
end BGT.Gap.Power.Rotations
