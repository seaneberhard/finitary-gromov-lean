/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwoScreens
public import PowerGap.FrontTwentySeventhMassCut

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Identifying a listed covariance with the one-input marginal. -/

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

def singleTail (tag : Ω) (D₀ : Type) : ({i // i ≠ tag} → D₀) ≃ (Vacant {tag} → D₀) where
  toFun g i := g ⟨i.val,by simpa using i.property⟩
  invFun g i := g ⟨i.val,by simpa using i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.reframed (h : Listed tag b₀ u L z) (g : {i // i ≠ tag} → D₀) :
    reframe (Sketch.splitAt tag D₀) b₀ u g = z (L (singleTail tag D₀ g)) := by
  have he (i) : loneChart tag D₀ ((Sketch.splitAt tag D₀).symm (i,g)) =
      (i,singleTail tag D₀ g) := by
    have hd (x) : loneChart tag D₀ x =
        ((Sketch.splitAt tag D₀ x).1,singleTail tag D₀ (Sketch.splitAt tag D₀ x).2) := rfl
    rw [hd,Equiv.apply_symm_apply]
  apply mat_injective
  ext v
  rw [← b₀.sum_repr' v]
  simp only [map_sum,map_smul,reframe,pack_at,h _,he]

def frontSlot (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.support (h : Listed tag b₀ u L z) (hs : ∀ i, u i ∈ P) (j : A₀) :
    z j ∈ frontSlot P E := by
  obtain ⟨g,rfl⟩ := ((singleTail tag D₀).trans L).surjective j
  rw [Equiv.trans_apply,← h.reframed g]
  intro x
  rw [← b₀.sum_repr' x,map_sum]
  refine P.sum_mem fun i _ => ?_
  rw [map_smul,reframe,pack_at]
  exact P.smul_mem _ (hs _)

variable [DecidableEq D₀] {D : Finset (Rot E)}

theorem Listed.fixed (h : Listed tag b₀ u L z) (mov : Steady D b₀ u δ)
    (en : ∑ j, ‖u j‖^2 ≤ 1) :
    Fixed D (fun U => congrIsometry U U) (mat (raw z)) δ := by
  have q := (mov.pairs tag).comm ((reframe_total (Sketch.splitAt tag D₀) b₀ u).le.trans en)
  have hv : raw (reframe (Sketch.splitAt tag D₀) b₀ u) = raw z := by
    unfold raw
    rw [← ((singleTail tag D₀).trans L).sum_comp]
    simp only [Equiv.trans_apply,h.reframed]
  rwa [hv] at q

end

/-! The motion from a spectral cut on one pair of slots. -/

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

theorem comm_complement (Q : Submodule ℝ E) (V : Rot E) :
    commError Qᗮ.starProjection V = commError Q.starProjection V := by
  rw [commError,commError,Q.starProjection_orthogonal',sub_mul,one_mul,mul_sub,mul_one]
  rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
    -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]

variable [DecidableEq D₀] {D : Finset (Rot E)} {H : Submodule ℝ (E ⊗[ℝ] E)}
    {v : (Ω → D₀) → E}

omit [Fintype A₀] in
theorem Listed.trim (h : Listed tag b₀ u L z) (hv : Listed tag b₀ v L (Hᗮ.starProjection ∘ z))
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (fix : Fixed D (fun U => congrIsometry U U) H.starProjection ε) :
    Steady D b₀ v (δ+2*ε) := by
  have r : reframe (Sketch.splitAt tag D₀) b₀ v =
      Hᗮ.starProjection ∘ reframe (Sketch.splitAt tag D₀) b₀ u := by
    funext g
    rw [hv.reframed,Function.comp_apply,Function.comp_apply,h.reframed]
  let c := rowBasis {l // l ≠ tag} D₀
  have p : ‖pack c (reframe (Sketch.splitAt tag D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  intro V hV
  have m : motion b₀ v V ≤ motion b₀ u V + ε := by
    rw [motion_regroup b₀ v V tag c,motion_regroup b₀ u V tag c,slice,r,first_packed,slice]
    refine (front_error _ Hᗮ.starProjection_norm_le _ _ _ _).trans (add_le_add le_rfl ?_)
    rw [comm_complement]
    exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (fix _ hV)
  linarith only [m,mov V hV]

end

/-! Trimming a listed tensor without losing support, motion or the correlation. -/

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

variable [DecidableEq D₀] {D : Finset (Rot E)} {θ γ : ℝ}

theorem Listed.spectral (g : Listed tag b₀ u L z) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1) (flat : SliceFlat z a)
    (tp : 0 < θ) (gp : 0 < γ) (q : θ+(finrank ℝ E:ℝ)^2*γ ≤ a)
    (low : 2*‖raw z‖^2 ≤ θ*(∑ j, ‖z j‖^2)) :
    ∃ (v : (Ω → D₀) → E) (y : A₀ → E ⊗[ℝ] E),
      Listed tag b₀ v L y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (δ+2*((finrank ℝ E:ℝ)^4*(γ⁻¹*δ))) ∧ TripleFlat y a ∧
      ∑ j, ‖z j‖^2 ≤ 2*(∑ j, ⟪z j,y j⟫) := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨s,sep,hi,lo⟩ := cut_position tp gp d e (dim.symm ▸ q :
    θ+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*γ ≤ a)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ z
  let v (j : Ω → D₀) := mat (y (L ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L y := fun _ => rfl
  have ap : 0 ≤ a := le_trans (by positivity) q
  refine ⟨v,y,hv,?_,?_,g.trim hv mov en ?_,
    ⟨flat.trim d b₀ s,ap,axis_frame d lo ap⟩,axis_gain d hi tp low⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => tp.trans (hi _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (z i)) 2).trans e
  intro V hV
  have b := d.cut (X:=op (congrIsometry V V)) sep gp (g.fixed mov en V hV)
  rw [dim,← pow_mul] at b
  exact b

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
