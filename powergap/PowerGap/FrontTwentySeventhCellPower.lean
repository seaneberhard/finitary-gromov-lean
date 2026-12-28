/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhBandCap

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Preserve separated labels in the corrected representation. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem reverse_in {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    S ⊆ withReverse S ∧ 1 ∈ withReverse S ∧ ∀ x ∈ withReverse S, x⁻¹ ∈ withReverse S := by
  refine ⟨fun _ a => mem_insert_of_mem (mem_union_left _ a),mem_insert_self _ _,?_⟩
  intro x h
  rcases mem_insert.mp h with rfl|h
  · rw [inv_one];exact mem_insert_self _ _
  apply mem_insert_of_mem
  rcases mem_union.mp h with j|j
  · exact mem_union_right _ (Finset.mem_inv.mpr ⟨x,j,rfl⟩)
  obtain ⟨y,v,rfl⟩ := Finset.mem_inv.mp j
  rw [inv_inv];exact mem_union_left _ v

omit [DecidableEq (Rot E)] [DecidableEq (BandGroup e π₀)] in
theorem corrected_separation (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (fit : plan.FitsCell t)
    (h : Tracks e π₀ X g₁ (2*(tower t 26235270)⁻¹))
    (l : Tracks e π₀ Y g₂ (2*(tower t 26235270)⁻¹))
    (s : 2*plan.η < ‖op X-op Y‖) :
    plan.η < ‖bandOp e π₀ g₁-bandOp e π₀ g₂‖ := by
  have a := cell_correction big dim (height_pos t 26231270)
  rw [Nat.cast_one,one_mul] at a
  have p : 0 ≤ 2*(tower t 26235270)⁻¹ := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (tower_pos _ _).le)
  have b := matrix_compare ((h.norm p).trans a) ((l.norm p).trans a)
  linarith only [s,b,fit.2.2.2.1,plan.eta]

end

/-! Count an indexed family by its corrected actions. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.band_packing [DecidableEq ι] {Ω : Type}
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ))
    (U : Finset Ω) (W : Ω → Rot E) (g : Ω → BandGroup e π₀)
    (w : ∀ i ∈ U, AtMost ((relatives s B)^windowN t 26234603 η)
      T (heightN t 26231270+heightN t 26231270) (W i))
    (tr : ∀ i ∈ U, Tracks e π₀ (W i) (g i) (2*(tower t 26235270)⁻¹))
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2*plan.η < ‖op (W i)-op (W j)‖) :
    U.card < 2^(plan.q 0) := by
  have dim := (finrank_eq_card_basis e.toBasis).symm
  have : Nonempty ι := Fintype.card_pos_iff.mp
    ((Nat.zero_le _).trans_lt (z.high.trans_eq dim.symm))
  have a (i) (x : i ∈ U) (j) (y : j ∈ U) (h : i ≠ j) :=
    corrected_separation z.big z.dim fit (tr i x) (tr j y) (sep _ x _ y h)
  have inj : Set.InjOn g (U:Set Ω) := by
    intro i x j y r
    by_contra ne
    have b := a i x j y ne
    rw [r,sub_self,norm_zero] at b
    exact plan.eta.not_gt b
  have v : HasLifts e π₀ (U.image g) ((relatives s B)^windowN t 26234603 η)
      T (heightN t 26231270+heightN t 26231270) (2*(tower t 26235270)⁻¹) := by
    intro h t
    obtain ⟨i,x,rfl⟩ := mem_image.mp t
    exact ⟨W i,w i x,tr _ x⟩
  obtain ⟨sub,one,rev⟩ := reverse_in (U.image g)
  rw [← card_image_of_injOn inj]
  refine plan.ascend dim miss one rev (m.band_cap z fit (v.sym ?_)) sub ?_
  · have := tower_pos t 26235270;positivity
  intro x hx y hy ne
  obtain ⟨i,p,rfl⟩ := mem_image.mp hx
  obtain ⟨j,q,rfl⟩ := mem_image.mp hy
  exact a i p j q (fun h => ne (congrArg g h))

end

/-! A finite bound for a cell of conjugators, conditional on the lower-dimensional packing scales. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

def FitsBands (X : Rot E) (plan : BandPlan (finrank ℝ E) n) :=
  ((bandLoss (angleBand X) n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ)

theorem FieldDesign.cell_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231270) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231270) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (h : ∀ Z ∈ A₁, ∀ Y ∈ A₁, ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    A₁.card < 2^(plan.q 0) := by
  by_cases ne : A₁.Nonempty
  · obtain ⟨Z,r⟩ := ne
    have a := height_le z.big (by decide : 26231270 ≤ 26231937)
    have g (Y : Rot E) (y : Y ∈ A₁) :=
      m.cell_action z (v.weaken a (Subset.refl _)) ((w _ y).weaken a (Subset.refl _))
      ((w _ r).weaken a (Subset.refl _)) (h _ r _ y)
    choose! G k using g
    refine m.band_packing z fit bands A₁ (fun Y => Z⁻¹*Y) G
      (fun _ y => (w _ r).inv.mul (w _ y)) k ?_
    intro U u V q l
    rw [shift_distance]
    exact sep _ u _ q l
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  positivity

end

/-! Maximal separated conjugates and the resulting loss in cardinality. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.cell_net (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231270) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231270) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (p : 0 ≤ ρ) (sm : 2*ρ ≤ cellRadius E) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), UDSeparated C ρ ∧
      A₁.card ≤ C.card*2^(plan.q 0) := by
  let f (Y : Rot E) := Y*X*Y⁻¹
  obtain ⟨C,u,a,e⟩ := ud.net (A₁.image f) p
  refine ⟨C,u,a,?_⟩
  let V (Z : Rot E) := A₁.filter fun Y => ‖op (f Y)-op Z‖ ≤ ρ
  have h (Z) : V Z ⊆ A₁ := filter_subset _ _
  have g (Z : Rot E) : (V Z).card ≤ 2^(plan.q 0) := by
    apply le_of_lt
    refine m.cell_count z fit bands v (fun _ j => w _ (h Z j))
      (fun _ j _ i => sep _ (h Z j) _ (h Z i)) ?_
    intro R r S s
    refine (norm_sub_le_norm_sub_add_norm_sub (op (f R)) (op Z) (op (f S))).trans ?_
    rw [norm_sub_rev (op Z)]
    exact (add_le_add (mem_filter.mp r).2 (mem_filter.mp s).2).trans
      ((two_mul ρ).symm.le.trans sm)
  have sub : A₁ ⊆ C.biUnion V := by
    intro Y y
    obtain ⟨Z,l,t⟩ := e _ (mem_image_of_mem f y)
    exact mem_biUnion.mpr ⟨Z,l,mem_filter.mpr ⟨y,t⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun Z _ => g Z).trans_eq (by rw [sum_const,smul_eq_mul])))

end

/-! A packing of conjugates in normalized distance from a projected trace-of-powers test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] in
theorem bands_from_powers (pl : 0 < l) (l₀ : l ≤ finrank ℝ E) (pn : 0 < n)
    (high : dR E-realTr P.starProjection ≤ plan.c/4*dR E)
    (power : dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤
      plan.c/16*l*n) : FitsBands X plan := by
  refine (angle_band_loss pl l₀ pn high power).trans_eq ?_
  change _ = plan.c*dR E
  ring

theorem FieldDesign.many_conjugates (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t) (fine : plan.η ≤ cellRadius E)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231270) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231270) Y)
    (sep : UDSeparated A₁ (2*plan.η)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(plan.q 0+plan.v*4) := by
  obtain ⟨D,u,g,a⟩ := m.cell_net z fit bands v w sep (half_pos (lt_of_lt_of_le
    (mul_pos (by norm_num) (inv_pos.mpr (tower_pos t 26232603))) fit.2.2.2.1)).le
      (by linarith only [fine] : 2*(plan.η/2) ≤ cellRadius E)
  have j := height_factor z.big (le_refl (heightN t 26231270)) (by decide)
    (by decide : 26231270 < 26231937) (by decide : 3 ≤ 80000)
  have k (Z) (z : Z ∈ D) : AtMost ((relatives s B)^windowN t 26234603 η)
      T (heightN t 26231937) Z := by
    obtain ⟨Y,h,rfl⟩ := mem_image.mp (u z)
    exact (((w _ h).mul v).mul (w _ h).inv).weaken (by omega) (Subset.refl _)
  obtain ⟨C,h,ap,r⟩ := m.code_extract z k g (by linarith only [fit.2.2.2.1]) fit.2.2.2.2
  refine ⟨C,h.trans u,ap,a.trans ((Nat.mul_le_mul_right _ r).trans_eq ?_)⟩
  rw [pow_add,mul_assoc,mul_comm (2^(plan.v*4))]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
