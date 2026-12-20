/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakCaptureCost

/-! A common subspace captures every small projection that is approximately fixed by the weak letters. This uses no Gaussian hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

omit [MeasurableSpace F] [BorelSpace F] [DecidableEq (Rot F)] in
theorem WeakFamily.dim (a : WeakFamily big k u B) : finrank ℝ F ≤ t^300000 :=
  (Nat.le_add_right _ _).trans a.room

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.rotation_rigid (a : WeakFamily big k u B) :
    Rigid (relatives u B) (fun V => op V) (t^280668) ((weak big).τ k) := by
  obtain ⟨b,h⟩ := a.ne
  have rig : Rigid u (fun i => op ((B b)⁻¹*B i)) (t^280668) ((weak big).τ k) :=
    a.rigid.rigid (Subset.rfl) (Nat.le_mul_of_pos_left _ (by positivity)) h
  intro Q p
  exact rig Q (fun i hi => p _ (mem_image.mpr ⟨(b,i),mem_product.mpr ⟨h,hi⟩,rfl⟩))

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.large_rigid (a : WeakFamily big k u B) :
    Rigid (relatives u B) (fun V => op V) (2*t^280668) ((weak big).τ k) := by
  intro Q p
  rcases a.rotation_rigid Q p with e|e
  · exact .inl (e.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
  · exact .inr (e.trans_le (Nat.le_mul_of_pos_left _ (by decide)))

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.common (a : WeakFamily big k u B) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ 2*t^280668 ∧
      Captures (relatives u B) id (2*t^280668) (slack big k 110) (tower t 10)⁻¹ Q := by
  apply CaptureBudget.common (m := 2^(t^30)) (g := (tower t 40)⁻¹)
    (τ := (weak big).τ k)
  refine ⟨a.large_rigid,weak_space big a.rank,(slack_pos _ _ _).le,
    inv_pos.mpr (tower_pos _ _),?_,inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
  all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
  · exact weak_capture_cost big k a.dim
  · exact weak_capture_small big a.dim
  · exact weak_capture_large big a.dim

end Sketch
end BGT.Gap.Power.Rotations
