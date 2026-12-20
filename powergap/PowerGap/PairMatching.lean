/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RoundedMean
public import PowerGap.HeavyFibre

/-! On a rounded product fibre the first coordinate is injective. Its exact cardinality enters the cost recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

omit [DecidableEq (Rot E)] in
theorem inverse_distance (X Y : Rot E) : separation X⁻¹ Y⁻¹ = separation X Y := by
  rw [← separation_left X,← separation_right Y,mul_inv_cancel,one_mul,mul_assoc,
    inv_mul_cancel,mul_one,separation_symm]

omit [DecidableEq (Rot E)] in
theorem round_injective (far : Apart a r) (fine : 2*δ ≤ r) (U Z : Rot E)
    (sub : s ⊆ a ×ˢ a) (close : ∀ p ∈ s, separation (p.1*U*p.2⁻¹) Z ≤ δ) :
    Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)) := by
  rintro ⟨X,Y⟩ p ⟨X',Y'⟩ q e
  change X = X' at e
  subst X'
  have l := close _ p
  have m := close _ q
  rw [separation_symm] at m
  have d := (separation_tri _ _ _).trans (add_le_add l m)
  change separation (X*U*Y⁻¹) (X*U*Y'⁻¹) ≤ δ+δ at d
  rw [separation_left,inverse_distance,← two_mul] at d
  have h := (mem_product.mp (sub p)).2
  have k := (mem_product.mp (sub q)).2
  exact Prod.ext rfl (by_contra fun ne => (far _ h _ k ne).not_ge (d.trans fine))

theorem fibre_mean (h : a.Nonempty) (p : 0 ≤ ε)
    (ne : s.Nonempty) (inj : Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)))
    (close : ∀ x ∈ s, ‖op (x.1*U*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ s, pairTest a U x) ≤ (1+meanScore a)^2*meanScore (s.image Prod.fst)+6*ε := by
  have q := flat_bound a U Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := s) (g := fun x => flatTest a U Z x.1+6*ε)
    (fun x e => round_pair h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

def bucket (a : Finset (Rot E)) (g : Rot E × Rot E → Rot E) (Z : Rot E) :=
  (a ×ˢ a).filter fun z => g z = Z

theorem bucket_data [Nontrivial E] (far : Apart a r) (fine : 2*δ ≤ r) (p : √(dR E)*δ ≤ ε)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤
      (1+meanScore a)^2*meanScore ((bucket a g Z).image Prod.fst) + 6*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have h := z x w
  have ep := (mul_nonneg (Real.sqrt_nonneg (dR E))
    ((norm_nonneg _).trans h)).trans p
  exact fibre_mean ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left (z i y) (Real.sqrt_nonneg _)).trans p))

end Sketch
end BGT.Gap.Power.Rotations
