/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshProbe
public import PowerGap.TurnArray

/-! Record each exceptional direction once across all slots. -/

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

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq L] in
theorem tagged_probe_change [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : Table M D)
    (tag : GoodTag q f) (p : 0 ≤ δ) (m : M) (w : L → Bool)
    (free : ‖V (goodProbe b q u m)-goodProbe b q u m‖ ≤ δ)
    (fix : ∀ x ∈ qᶜ, ‖V (b x)-b x‖ ≤ δ) :
    ‖V (probe b (tagged f u) (m,w))-probe b (tagged f u) (m,w)‖ ≤ 2*δ := by
  obtain ⟨z,h⟩ := common_tag tag
  rw [probe_split b u h,map_add,add_sub_add_comm,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,walsh_abs,one_mul]
    exact free
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have le := sum_le_sum (s := qᶜ) fix
  simp only [sum_const,nsmul_eq_mul] at le
  simp only [map_smul,← smul_sub,norm_smul,sign_norm,one_mul]
  exact le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) p)

variable {A : Type} [Finite A] {s : Finset A}

omit [DecidableEq I] [DecidableEq L] in
theorem freeze_tagged [Nonempty D] (ne : s.Nonempty) (U : A → Rot E) (W : Rot E)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (tag : GoodTag q f)
    (l : ℕ) (ρ : ℝ) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*((Fintype.card (I × M)+qᶜ.card)*finrank ℝ E))*price r U ρ ∧
      ∀ a ∈ r, ∀ c ∈ r, ∀ i j,
        ‖((U a*W)⁻¹*(U c*W)) (probe b (tagged f (u i)) j)-probe b (tagged f (u i)) j‖ ≤
          2*((2:ℝ)^l)⁻¹ := by
  let T := (I × M) ⊕ ↥(qᶜ)
  let e := Fintype.equivFin T
  let v : T → E := Sum.elim (fun p => goodProbe b q (u p.1) p.2) (fun x => b x)
  have vn (p : T) : ‖v p‖ ≤ 1 := by
    cases p with
    | inl x => exact good_probe_norm _ _ _ _
    | inr x => exact (b.orthonormal.norm_eq_one x.val).le
  obtain ⟨r,sub,good,keep,k⟩ := fix_tuple ne U (fun x => W (v (e.symm x)))
    (fun x => (W.norm_map _).le.trans (vn _)) l ρ
  rw [show Fintype.card T = Fintype.card (I × M)+qᶜ.card by
    unfold T; rw [Fintype.card_sum,Fintype.card_coe]] at keep
  refine ⟨r,sub,good,keep,fun a ha c hc i j => ?_⟩
  have m (p : T) : ‖((U a*W)⁻¹*(U c*W)) (v p)-v p‖ ≤ ((2:ℝ)^l)⁻¹ := by
    have d := k c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (U a*W).norm_map,map_sub]
    change ‖(U a*W) ((U a*W).symm ((U c*W) (v p)))-(U a*W) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  exact tagged_probe_change b _ tag (by positivity) j.1 j.2 (m (.inl (i,j.1)))
    (fun x hx => m (.inr ⟨x,hx⟩))

end Sketch
end BGT.Gap.Power.Rotations
