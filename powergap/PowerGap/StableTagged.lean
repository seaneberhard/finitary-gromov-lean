/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableCell
public import PowerGap.WalshFreeze

/-! Freeze all exceptional coordinates once by recording a square compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}
  {A : Type} [Finite A] {s r : Finset A} [DecidableEq (Rot E)]
  {U : A → Rot E} {W : Rot E} {t i h n : ℕ} {P : Submodule ℝ E}

set_option exponentiation.threshold 25000000

omit [DecidableEq I] [DecidableEq L] in
theorem freeze_tagged_stable [Nonempty D] (big : 6000001 ≤ t)
    (ne : r.Nonempty) (inc : r ⊆ s) (hw : W ∈ (relatives s U)^n)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (tag : GoodTag q f)
    (bad : ∀ x ∉ q, b x ∈ P) (stable : Fixed (relatives s U) id P.starProjection δ)
    (bd : (2*(n:ℝ)+1)*δ ≤ (tower t 1164750)⁻¹)
    (ρ : ℝ) :
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ρ ≤ 2^((t^10+3)*(finrank ℝ P)^2+(t^9+3)*(Fintype.card (I × M)*finrank ℝ E))*price z U ρ ∧
      ∀ a ∈ z, ∀ c ∈ z, ∀ i j,
        ‖((U a*W)⁻¹*(U c*W)) (probe b (tagged f (u i)) j)-probe b (tagged f (u i)) j‖ ≤
          2*((2:ℝ)^(t^9))⁻¹ := by
  obtain ⟨y,sub,good,keep,k⟩ := freeze_relative ne inc stable hw
    (inv_pos.mpr (tower_pos _ _)).le bd (freeze_precision big) ρ
  let T := I × M
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b q (u p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨z,s',n',g,k'⟩ := fix_tuple good U (fun x => W (v (e.symm x)))
    (fun x => (W.norm_map _).le.trans (vn _)) (t^9) ρ
  refine ⟨z,s'.trans sub,n',?_,fun a ha c hc i j => ?_⟩
  · rw [pow_add,mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ g)
  have m (p : T) : ‖((U a*W)⁻¹*(U c*W)) (v p)-v p‖ ≤ ((2:ℝ)^(t^9))⁻¹ := by
    have d := k' c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (U a*W).norm_map,map_sub]
    change ‖(U a*W) ((U a*W).symm ((U c*W) (v p)))-(U a*W) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b _ tag (by positivity) j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := k a (s' ha) c (s' hc) _ (bad _ (mem_compl.mp hx))
  rwa [b.orthonormal.norm_eq_one,mul_one] at l

end Sketch
end BGT.Gap.Power.Rotations
