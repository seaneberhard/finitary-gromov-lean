/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaddedBudget

/-! Retain a large cell of the adjusted rotations on which the chosen sampled covariance is nearly fixed on the left. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

omit [DecidableEq I] in
theorem freeze [Nonempty D] (ne : s.Nonempty) (U : L → Rot E)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (l : ℕ) (ρ : ℝ) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*(Fintype.card (I × M)*finrank ℝ E))*price r U ρ ∧
      ∀ a ∈ r, ∀ c ∈ r, ∀ i j, ‖((U a)⁻¹*U c) (probe b (u i) j)-probe b (u i) j‖ ≤
        ((2:ℝ)^l)⁻¹ := by
  let f := Fintype.equivFin (I × M)
  let v := fun p : I × M => probe b (u p.1) p.2
  obtain ⟨r,sub,good,keep,k⟩ := fix_tuple ne U (fun x => v (f.symm x))
    (fun x => probe_norm _ _ _) l ρ
  refine ⟨r,sub,good,keep,fun a ha c hc i j => ?_⟩
  have e := k c hc a ha (f (i,j))
  rw [f.symm_apply_apply] at e
  rw [← (U a).norm_map,map_sub]
  change ‖U a ((U a).symm (U c (v (i,j))))-U a (v (i,j))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem probe_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^1164730)
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 1164960))
    (u : I → Table (Fin (t^674000)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^674000))) :
    ∃ r ⊆ s, r.Nonempty ∧
      price s U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^1899968)*price r U ((weak big).ρ 0) ∧
      ∀ x ∈ r, ∀ y ∈ r,
        ‖(op (U x) - op (U y))*mat (sampled u v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^674000) := ⟨by positivity⟩
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3799994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨r,sub,n,keep,fix⟩ := freeze ne U b u (t^9) ((weak big).ρ 0)
  refine ⟨r,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact probe_cost big ord
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨sub hy,sub hx⟩,rfl⟩
  have d : Fintype.card D ≤ t^3000001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^3000001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^674000)) ≤ t^3000001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp (by decide)
  have p := padded_motion b (mul_nonneg ((block_δ big i).le.trans (block_base big i h))
    (tower_pos _ _).le) (test _ m) (fix y hy x hx) (pad_cost big d d) (pad_cost big sz d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 1164740) (by decide)
    (test_small big a.index a.stage) (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations
