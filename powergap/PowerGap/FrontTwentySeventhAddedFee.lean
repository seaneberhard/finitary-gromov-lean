/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhLowFit

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Apply the existing insertion test to the projection captured by the selected window. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I]

theorem Selected.masked_bound (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000) (j : Ω)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : F) (en : ‖X‖ ≤ 1)
    (move : ∀ V ∈ relatives u B, ‖X - liftRot b₀ c₀ V X‖ ≤ tower t 20 * rankTime t k η i) :
    energy (shadow z₀ (fun x => ⟪X,c₀ x⟫)) ≤
      8*links b₀ J K j (shadow z₀ (fun x => ⟪X,c₀ x⟫))+(tower t 10)⁻¹ := by
  let c := tails j D₀
  have m : InPlace b₀ c u B (focusAt b₀ c₀ j X) (tower t 20 * rankTime t k η i) := by
    intro V hv
    unfold c
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact move V hv
  have n : ‖focusAt b₀ c₀ j X‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have o := (Fintype.card_subtype_le (fun a : Ω => a ≠ j)).trans ord
  obtain ⟨Y,g,e⟩ := d.low_fit z stop ext fix al o n m
  obtain ⟨sm,a⟩ := z.insertion_cost (o.trans
    (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 12992000)))
  have al' : Aligned b₀ z₀ (forbidden J K C) := by rwa [ext.field]
  have r : 8*(4*(finrank ℝ (forbidden J K C):ℝ) +
      Fintype.card ({l // l ≠ j} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ) := by
    rw [ext.field]
    linarith only [a,z.rank_ratio ext.rank,Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)]
  have v := (masked_estimate z.units al' ((Nat.zero_le _).trans_lt z.high) sm r
    (focusAt b₀ c₀ j X) Y g).trans (add_le_add le_rfl e)
  rwa [show entries b₀ j (focusAt b₀ c₀ j X) = fun l => ⟪X,c₀ l⟫ from
    funext (entries_focus b₀ c₀ j X)] at v

end

/-! All reduced covariances through order sixteen pass the existing contraction tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

theorem Selected.small_tests (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    {X : (Ω → D₀) → ℝ} (norm : energy X ≤ 1)
    (mov : ∀ V ∈ relatives u B, 4*energy (fun x => X x - turn b₀ V X x) ≤
      (tower t 20 * rankTime t k η i)^2) :
    Tested b₀ J K z₀ 16 (tower t 10)⁻¹ X := by
  intro S g j
  let c := EuclideanSpace.basisFun (S ⊕ S → D₀) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^100000 := by
    have t₀ := z.big
    rw [Fintype.card_sum,Fintype.card_coe]
    exact (by omega : S.card + S.card ≤ t).trans (Nat.le_self_pow (by decide) _)
  have a : ‖vector c (reduced S X)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives u B) :
      ‖vector c (reduced S X)-liftRot b₀ c V (vector c (reduced S X))‖ ≤
        tower t 20 * rankTime t k η i := by
    apply le_of_sq_le_sq _ (mul_nonneg (tower_pos _ _).le (d.time_cost z (by omega)).1)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (mov V v)
  have e := d.masked_bound z stop ext fix al size (.inl j) c _ a w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end

/-! All reduced covariances up to the growing cutoff pass the existing contraction tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

theorem Selected.many_tests (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    {X : (Ω → D₀) → ℝ} (norm : energy X ≤ 1)
    (mov : ∀ V ∈ relatives u B, 4*energy (fun x => X x - turn b₀ V X x) ≤
      (tower t 20 * rankTime t k η i)^2) :
    Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ X := by
  intro S g j
  let c := EuclideanSpace.basisFun (S ⊕ S → D₀) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^100000 := by
    have t₀ := z.big
    rw [Fintype.card_sum,Fintype.card_coe]
    have g₁ : S.card + S.card ≤ t * t^4 := by
      rw [← two_mul]
      exact Nat.mul_le_mul (by omega) g
    rw [← pow_succ'] at g₁
    exact g₁.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have a : ‖vector c (reduced S X)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives u B) :
      ‖vector c (reduced S X)-liftRot b₀ c V (vector c (reduced S X))‖ ≤
        tower t 20 * rankTime t k η i := by
    apply le_of_sq_le_sq _ (mul_nonneg (tower_pos _ _).le (d.time_cost z (by omega)).1)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (mov V v)
  have e := d.masked_bound z stop ext fix al size (.inl j) c _ a w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end

/-! Two nested orthogonal projections have a common eigenbasis. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem eigen_nest (h : P ≤ C) {y : E}
    (e : P.starProjection y + C.starProjection y = η • y) :
    (P.starProjection y = 0 ∨ y ∈ P) ∧ (C.starProjection y = 0 ∨ y ∈ C) := by
  have a := congrArg P.starProjection e
  rw [map_add,proj_nested h,proj_nested le_rfl,map_smul,← two_smul ℝ] at a
  have g : η = 2 ∨ P.starProjection y = 0 := by
    have m : (η-2) • P.starProjection y = 0 := by rw [sub_smul,a,sub_self]
    exact (smul_eq_zero.mp m).imp sub_eq_zero.mp id
  have b (k : η ≠ 0) : y ∈ C := by
    have v : η • y ∈ C := e ▸ C.add_mem (h (proj_mem P y)) (proj_mem C y)
    simpa only [inv_smul_smul₀ k] using C.smul_mem η⁻¹ v
  rcases g with g|g
  · subst η
    have l := b (by norm_num)
    rw [starProjection_eq_self_iff.mpr l,two_smul] at e
    exact ⟨.inr (starProjection_eq_self_iff.mp (add_right_cancel e)),.inr l⟩
  refine ⟨.inl g,?_⟩
  by_cases m : η = 0
  · rw [m,zero_smul,g,zero_add] at e
    exact .inl e
  exact .inr (b m)

end

/-! Choosing a common orthonormal basis on the old and the enlarged exceptional spaces. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem aligned_index (b : OrthonormalBasis D₀ ℝ E)
    (h : ∀ j, Pᗮ.starProjection (b j) = 0 ∨ b j ∈ Pᗮ) :
    ∃ q, Aligned b q P := by
  classical
  refine ⟨univ.filter (fun j => b j ∈ Pᗮ),fun j => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next g => rw [one_smul,starProjection_eq_self_iff.mpr g]
  next g => rw [zero_smul,(h j).resolve_right g]

theorem align_two (h : P ≤ C) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q w : Finset (Fin (finrank ℝ E))),
      Aligned b q C ∧ Aligned b w P := by
  let A := Cᗮ.starProjection + Pᗮ.starProjection
  have g : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪Cᗮ.starProjection x + Pᗮ.starProjection x,y⟫ =
      ⟪x,Cᗮ.starProjection y + Pᗮ.starProjection y⟫
    rw [inner_add_left,inner_add_right]
    exact congrArg₂ (·+·) (Cᗮ.starProjection_isSymmetric x y) (Pᗮ.starProjection_isSymmetric x y)
  obtain ⟨b,a,e⟩ := exists_diagonal g
  have f (j) := eigen_nest (orthogonal_le h) (y := b j) (η := a j) (e.eval j)
  obtain ⟨q,hq⟩ := aligned_index b (fun j => (f j).1)
  obtain ⟨w,hw⟩ := aligned_index b (fun j => (f j).2)
  exact ⟨b,q,w,hq,hw⟩

theorem aligned_extra_count (a : Aligned b₀ z₀ C) (b : Aligned b₀ z₁ P) :
    (z₀ᶜ ∩ z₁).card ≤ finrank ℝ (extra P C) := by
  rw [← axis_rank b₀]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,h⟩ := mem_inter.mp x.prop
  exact ⟨b.left _ h,a.right _ (mem_compl.mp g)⟩

end

/-! The trace of a supported tensor sees only the newly added directions. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

omit [Fintype Ω] in
theorem smaller_trace (s : ScalarList J K) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ) (z₀ : Finset D₀)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped z₀ᶜ (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  by_cases m : a ∈ z₁
  · by_cases n : c ∈ z₁
    · simp [clipped,gate,m,n]
    simp [clipped,block_entry s g v m n]
  have e : scalars b₀ x (Function.update (Function.update y none a) j c) = 0 := by
    rw [scalars,Function.update_of_ne (Ne.symm hj),Function.update_self]
    exact (mem_orthogonal' _ _).mp (support _) _ (g.right _ m)
  rw [e,mul_zero,mul_zero]

end

/-! The harmonic term in the weighted recursion costs only the added rank. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}

theorem supported_fee [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (a : Aligned b₀ z₀ (forbidden J K C)) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) :
    Fee b₀ J K z₀ (scalars b₀ x) none
      (4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2) := by
  rw [add_mul]
  refine clip_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_
  intro j hj B v
  rw [cancel_blocks s a v none j _ (harm j hj v),cut_neg,smaller_trace s g support z₀ v hj]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
