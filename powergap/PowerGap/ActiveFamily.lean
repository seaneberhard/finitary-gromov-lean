/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBlend

/-! Simultaneous descent for a family of errors, including errors from scalar rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C : Set (E →L[ℝ] E)} {D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def ActiveFamily (C : Set (E →L[ℝ] E)) (D : Finset (Rot E)) (m : ℕ) (ε : ℝ) (A : E →L[ℝ] E) :=
  ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ C, ‖W*op U*A‖ ≤ ε

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem ActiveFamily.blend (active : ActiveFamily C D (j+1) ε A) (v : V ∈ D) :
    ActiveFamily C D j ε (blend (op V*A*op V⁻¹) A) := by
  intro i hi U u W w
  apply blend_restrict _ (active i (by omega) U u W w)
  rw [mul_assoc W,← map_mul]
  exact active (i+1) (by omega) (U*V) (by rw [pow_succ]; exact mul_mem_mul u v) W w

theorem ActiveFamily.smooth (active : ActiveFamily C D m ε A)
    (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 1) (close : ‖vec (A-1)‖^2 ≤ a) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧
      (∀ W ∈ C, ‖W*B‖ ≤ ε) ∧ ∀ U ∈ D, commError B U ≤ δ := by
  by_contra! bad
  have move (k : ℕ) (le : k ≤ m) : ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧ ActiveFamily C D (m-k) ε B ∧
      ‖vec B‖^2 + k*δ^2/4 ≤ finrank ℝ E := by
    induction k with
    | zero =>
      refine ⟨A,bound,close,active,?_⟩
      simpa using (vec_bound A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) bound))
    | succ k ih =>
      obtain ⟨B,b,g,z,f⟩ := ih (by omega)
      have eq (W : E →L[ℝ] E) (w : W ∈ C) : ‖W*B‖ ≤ ε := by
        have y := z 0 (Nat.zero_le _) 1 (by simp) W w
        rwa [map_one,mul_one] at y
      obtain ⟨U,u,d⟩ := bad B b g eq
      obtain ⟨j,t,h⟩ := conjugate_blend U B pos d
      rw [show m-k = m-(k+1)+1 by omega] at z
      refine ⟨_,j.trans b,t.trans g,z.blend u,?_⟩
      rw [Nat.cast_succ]
      linarith only [h,f]
  obtain ⟨B,_,_,_,p⟩ := move m le_rfl
  linarith only [p,many,sq_nonneg ‖vec B‖]

end Sketch
end BGT.Gap.Power.Rotations
