/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleBins
public import PowerGap.RobustParts

/-! For each list of bins choose two test sets per power, shared by every list in those bins. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

abbrev Stamp (M : ℕ) := Fin (256*M+1) × Fin (256*M+1)

variable {B : Type} {M : ℕ}

def phaseStamp (M : ℕ) (z : B → ℂ) (h : ∀ i, ‖z i‖ = 1) : B → Stamp M := fun i =>
  (⟨_,bin_small ((Complex.abs_re_le_norm _).trans (h i).le) M⟩,
    ⟨_,bin_small ((Complex.abs_im_le_norm _).trans (h i).le) M⟩)

theorem stamp_close {z w : B → ℂ} {p : ∀ i, ‖z i‖ = 1} {q : ∀ i, ‖w i‖ = 1}
    (eq : phaseStamp M z p = phaseStamp M w q) (i : B) (j : Fin M) :
    ‖(z i)^(j.val+1)-(w i)^(j.val+1)‖ ≤ 1/32 := by
  have e := congrFun eq i
  have h := encode_close (M := M) (p i) (q i)
    (congrArg (fun a => a.1.val) e) (congrArg (fun a => a.2.val) e)
  refine (powers_lip (p i).le (q i).le _).trans ?_
  have x : (↑(j.val+1:ℕ):ℝ) ≤ M := by exact_mod_cast j.isLt
  linarith only [h,mul_le_mul_of_nonneg_right x (norm_nonneg (z i-w i))]

variable [Fintype B]

theorem stamp_sets (s : B → Stamp M) (j : Fin M) :
    ∃ a : Bool → Finset B, (∀ r, Fintype.card B ≤ 32*(a r).card) ∧
      ∀ (z : B → ℂ) (p : ∀ i, ‖z i‖ = 1), phaseStamp M z p = s →
        ‖∑ i, (z i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ) →
        ∀ i ∈ a true, ∀ k ∈ a false, 1/4 ≤ ‖(z i)^(j.val+1)-(z k)^(j.val+1)‖ := by
  by_cases h : ∃ (w : B → ℂ) (q : ∀ i, ‖w i‖ = 1), phaseStamp M w q = s ∧
      ‖∑ i, (w i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ)
  · obtain ⟨w,q,eq,low⟩ := h
    obtain ⟨a,g,f⟩ := robust_circle_parts (fun i => (w i)^(j.val+1))
      (by intro i; rw [norm_pow,q,one_pow]) low
    refine ⟨a,g,?_⟩
    intro z p e _ i hi k hk
    have u := stamp_close (eq.trans e.symm) i j
    have v := stamp_close (e.trans eq.symm) k j
    have a₁ := f i hi k hk
    have a₂ := norm_sub_le_norm_sub_add_norm_sub ((w i)^(j.val+1)) ((z i)^(j.val+1)) ((w k)^(j.val+1))
    have a₃ := norm_sub_le_norm_sub_add_norm_sub ((z i)^(j.val+1)) ((z k)^(j.val+1)) ((w k)^(j.val+1))
    linarith only [u,v,a₁,a₂,a₃]
  exact ⟨fun _ => univ,fun _ => by rw [card_univ]; omega,
    fun z p e low => (h ⟨z,p,e,low⟩).elim⟩

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
