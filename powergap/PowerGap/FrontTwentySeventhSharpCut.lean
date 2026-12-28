/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpPick

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A direct covariance cut with loss linear in the reciprocal purity. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.direct {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : SliceFlat x (3/(finrank ℝ E:ℝ)))
    (ac : Across x (3/(finrank ℝ E:ℝ)))
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ ‖raw (groupedRows x)‖^2*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have tp : 0 < τ := dp.trans_le dim
  have margin (w : ℝ) (hw : 1 ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    exact mass_margin dp dim (one_le_mul_of_one_le_of_one_le hw (by linarith))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := pick_weighted d e ac rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) (by positivity) margin
  have wp : 0 < w := by linarith
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  have big : 3/(finrank ℝ E:ℝ) ≤ w*(3/(finrank ℝ E:ℝ)) := le_mul_of_one_le_left (by positivity) hw
  have a : SliceFlat x (w*(3/(finrank ℝ E:ℝ))) :=
    ⟨fun t => (flat.left t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _)),
      fun t => (flat.right t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _))⟩
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨a.trim d b₀ s,ap,axis_frame d lo₀ ap⟩,hw,pay⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  intro V hV
  have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
  rw [dim₀,← pow_mul] at t₀
  exact t₀

def TwoIndex.original (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {i.val} → D₀) ≃ (Vacant o → D₀) × D₀ :=
  (singleTail i.val D₀).symm.trans (h.tail D₀)

omit [Fintype Ω] [DecidableEq D₀] in
theorem TwoIndex.original_listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed i.val b₀ u (h.original D₀) (h.source b₀ u) := by
  intro v
  change u v = mat (h.source b₀ u (h.tail D₀ (Sketch.splitAt i.val D₀ v).2)) (b₀ (Sketch.splitAt i.val D₀ v).1)
  rw [h.single,reframe,pack_at,Prod.mk.eta,Equiv.symm_apply_apply]

theorem TwoIndex.direct (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (Vacant o → D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed i.val b₀ v (h.original D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ purity (splitSet o D₀) u*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have v := (h.original_listed b₀ u).direct support (move.relax (by linarith : 20*δ ≤ 40*δ))
    en flat across big dp dim nn
  rw [h.retained] at v
  exact v

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
