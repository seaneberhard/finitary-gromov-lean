/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhDetectRebase
public import PowerGap.RotationDistance
public import PowerGap.BridgeMean

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A maximal family with no immediate returns. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem return_net [Nontrivial E] (s : ScalarList J K) (D : Finset (Rot E)) :
    ∃ A ⊆ D, ThinFamily A id J ∧ ∀ X ∈ D, ∃ Y ∈ A, 1/100 < bias J (Y⁻¹*X) := by
  let test (a : Finset (Rot E)) := ThinFamily a id J
  have ok : (D.powerset.filter test).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [test,ThinFamily]⟩⟩
  obtain ⟨a,ha,m⟩ := exists_max_image _ Finset.card ok
  obtain ⟨p,q⟩ := mem_filter.mp ha
  have r := mem_powerset.mp p
  refine ⟨a,r,q,?_⟩
  intro X x
  by_contra! low
  have h : X ∉ a := by
    intro e
    have k := low X e
    rw [inv_mul_cancel,bias,map_one,ctau_one (field_skew s).1,norm_one] at k
    norm_num at k
  have b : insert X a ∈ D.powerset.filter test := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset x r),?_⟩
    intro Y y Z z n
    rcases mem_insert.mp y with rfl|u <;> rcases mem_insert.mp z with rfl|v
    · exact (n rfl).elim
    · have g := bias_reverse s (Z⁻¹*Y)
      rw [mul_inv_rev,inv_inv] at g
      exact g.le.trans (low _ v)
    · exact low _ u
    exact q _ u _ v n
  have a₀ := m _ b
  rw [card_insert_of_notMem h] at a₀
  omega

end

/-! A uniformly separated return cluster embeds at constant resolution in the complex disc. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem return_metric [Nontrivial E] (s : ScalarList J K)
    (h : 1-bias J X ≤ 1/10^28) (k : 1-bias J Y ≤ 1/10^28) :
    separation X Y ≤ 2/10^12+‖rotTrace J X-rotTrace J Y‖ := by
  have d (V : Rot E) (b : 1-bias J V ≤ 1/10^28) :
      ‖point V-frame (scaleMatrix J (rotTrace J V))‖ ≤ 1/10^12 := by
    change ‖frame (op V)-_‖ ≤ _
    rw [← frame_sub]
    apply le_of_sq_le_sq _ (by norm_num)
    change ‖frame (deviation J V)‖^2 ≤ _
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1)]
  let w (U : Rot E) := frame (scaleMatrix J (rotTrace J U))
  have c : ‖w X-w Y‖ ≤ ‖rotTrace J X-rotTrace J Y‖ := by
    unfold w
    rw [← frame_sub]
    exact (frame_small _).trans (scale_difference (scalar_cases s).1 _ _)
  have a := norm_sub_le_norm_sub_add_norm_sub (point X) (w X) (point Y)
  have b := norm_sub_le_norm_sub_add_norm_sub (w X) (w Y) (point Y)
  rw [norm_sub_rev (w Y)] at b
  change ‖point X-point Y‖ ≤ _
  linarith only [a,b,c,d _ h,d _ k]

theorem return_cap [Nontrivial E] (s : ScalarList J K) (sep : HSSeparated D (1/10^11))
    (h : ∀ X ∈ D, 1-bias J (Z⁻¹*X) ≤ 1/10^28) : D.card ≤ 2^84 := by
  let u (X : Rot E) := rotTrace J (Z⁻¹*X)
  have a (X : Rot E) (_ : X ∈ D) : ‖u X‖ ≤ 1 := rotTrace_bound s _
  have b (X : Rot E) (x : X ∈ D) (Y : Rot E) (y : Y ∈ D) (n : X ≠ Y) :
      1/10^12+1/10^12 ≤ ‖u X-u Y‖ := by
    have v := return_metric s (h X x) (h Y y)
    rw [separation_left] at v
    have l : 1/10^11 < separation X Y := sep _ x _ y n
    unfold u
    linarith only [v,l]
  have g := ball_count D u (l:=42) (by norm_num : (0:ℝ) < 1/10^12) (by norm_num) a b
  rw [Complex.finrank_real_complex] at g
  exact g

end

/-! The high-bias hypothesis and its consequences for short families. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def HighLaw (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 150000*n), 1/100 < bias J X → 1-bias J X ≤ 1/10^28

structure FamilyRules (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop where
  first : ∀ Y ∈ A, ∀ X ∈ A, 1/100 < bias J (Y⁻¹*X) → 1-bias J (Y⁻¹*X) ≤ 1/10^28
  safe : ReturnFamily J (heightN t 25488000) (t^20277000) (invPower t 32400) A id

omit [DecidableEq (Rot E)]

theorem FamilyRules.restrict (h : FamilyRules J t A₁) (a : A₂ ⊆ A₁) :
    FamilyRules J t A₂ :=
  ⟨fun _ u _ v => h.first _ (a u) _ (a v),fun _ u _ v => h.safe _ (a u) _ (a v)⟩

theorem FamilyRules.thin [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11)) :
    ∃ B ⊆ A₁, ThinFamily B id J ∧ A₁.card ≤ B.card*2^84 := by
  obtain ⟨A,a,b,c⟩ := return_net s A₁
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => 1/100 < bias J (V⁻¹*X)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  have f (V : Rot E) (v : V ∈ A) : (C V).card ≤ 2^84 := by
    have u : C V ⊆ A₁ := filter_subset _ _
    exact return_cap (Z:=V) s (fun _ x _ y => e _ (u x) _ (u y))
      (fun _ x => h.first V (a v) _ (u x) (mem_filter.mp x).2)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum f).trans_eq (by rw [sum_const,smul_eq_mul])

end

/-! Small changes of radius inside the chosen interval. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem move_index (big : 120000000 ≤ t) (l : 3 ≤ j) (v : j < k)
    (m : b₀ ≤ t^i₀) (o : i₀ ≤ t^2) (n : ℕ) :
    b₀*(heightN t j*n) ≤ heightN t k*n := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right n ?_
  refine (Nat.mul_le_mul_right _ (height_poly big m o l)).trans ?_
  rw [← sq]
  exact height_raise big v (by omega)

omit [FiniteDimensional ℝ E] in
theorem range_pair (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (l : 3 ≤ j) (v : j < k)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (y : Y ∈ normalRange D T q (heightN t j*n)) :
    X⁻¹*Y ∈ normalRange D T q (heightN t k*n) := by
  refine range_le one ?_ (range_mul one (range_inv sym x) y)
  rw [← two_mul]
  exact move_index big l v (by rw [pow_one]; omega : 2 ≤ t^1) (one_le_pow₀ (by omega)) _

end

/-! A common power range for all pairs, conditional on the high-bias dichotomy. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Platform.mid (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (l : j ≤ 240000) : heightN t j*n ≤ heightN t 26227937 :=
  (Nat.mul_le_mul_right n (height_le big l)).trans
    (v.1.span.trans (height_le big (by decide)))

theorem Platform.rules (v : Platform (relatives s B) T t n
      (reachField η (tower t 26268770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26268770)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26268770))
      (heightN t 140000*n)) :
    FamilyRules J t G₀ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have a (X : Rot E) (x : X ∈ G₀) (Y : Rot E) (y : Y ∈ G₀) :=
    range_pair b o (relatives_inv s B) (by decide : 3 ≤ 140000) (by decide : 140000 < 145000)
      (u x) (u y)
  constructor
  · exact fun X x Y y => h _ (range_le o
      (Nat.mul_le_mul_right n (height_le b (by decide : 145000 ≤ 150000))) (a X x Y y))
  intro X x Y y
  have r := a X x Y y
  refine ⟨word_central z.left (in_range.mp r).1,?_⟩
  intro i i₀ hit
  have k : 20277000 ≤ t^2 := by
    exact le_trans (by omega : 20277000 ≤ t) (Nat.le_self_pow (by decide) _)
  have g := range_le o (move_index b (by decide : 3 ≤ 145000) (by decide : 145000 < 150000)
    i₀ k n) (range_pow o r i)
  exact v.flat m z g (v.mid b (by decide)) (h _ g hit)

end

/-! Unit vectors for the trace restricted to the large subspace. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

def scaledPoint (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  ‖frame P.starProjection‖⁻¹ • frame M

theorem scaled_factor (P : Submodule ℝ E) : ‖frame P.starProjection‖^2=tau P.starProjection := by
  rw [frame_square,proj_adj,proj_sq]

theorem scaled_unit (h : 0 < tau P.starProjection) (X : Rot E) :
    ‖scaledPoint P (op X*P.starProjection)‖ = 1 := by
  have d : ‖frame P.starProjection‖ ≠ 0 := fun e => by
    rw [← scaled_factor,e] at h
    norm_num at h
  rw [scaledPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    frame_left,inv_mul_cancel₀ d]

theorem scaled_dot (P : Submodule ℝ E) (M N : E →L[ℝ] E) :
    ⟪scaledPoint P M,scaledPoint P N⟫ =
      (tau P.starProjection)⁻¹*⟪frame M,frame N⟫ := by
  have f {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (x y : G) (r : ℝ) :
      ⟪r⁻¹ • x,r⁻¹ • y⟫ = (r^2)⁻¹*⟪x,y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow]
  rw [← scaled_factor]
  exact f (frame M) (frame N) _

theorem scaled_pair [Nontrivial E] (P : Submodule ℝ E) (X Y : Rot E) :
    ⟪scaledPoint P (op X*P.starProjection),scaledPoint P (op Y*P.starProjection)⟫ =
      (tau P.starProjection)⁻¹*tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [scaled_dot,frame_inner,transpose_mul,proj_adj,adj_op_inv,← mul_assoc,
    tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,mul_assoc,← map_mul]

theorem scaled_square (P : Submodule ℝ E) (D : Finset (Rot E)) :
    ‖scaledPoint P (lead P D)‖^2 = (tau P.starProjection)⁻¹ * level P D := by
  rw [← real_inner_self_eq_norm_sq,scaled_dot,real_inner_self_eq_norm_sq (frame (lead P D))]
  rfl

theorem scaled_mean [Nontrivial E] (P : Submodule ℝ E) (D : Finset (Rot E)) :
    (𝔼 X ∈ D, ⟪scaledPoint P (op X*P.starProjection), scaledPoint P (lead P D)⟫)
      = ‖scaledPoint P (lead P D)‖^2 := by
  simp_rw [scaled_dot]
  rw [← Finset.mul_expect,score_center,scaled_square]

end

/-! Starting from the angular rank test, with the projected trace. -/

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
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open Sketch.Spectrum

theorem projected_mass [Nontrivial E] (big : 120000000 ≤ t)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) : 1/2 ≤ tau P.starProjection := by
  have h := invPower_tiny (by omega : 6000001 ≤ t) (by decide : 1 ≤ 70000)
  rw [invPower,power,Nat.cast_pow] at h
  exact le_trans (by linarith only [h]) (projection_lower r (by omega))

theorem start_count {d : ℕ} (big : 120000000 ≤ t) (p : 0 < d) :
    2^(d*t^27183465)*2^84 ≤ 2^(d*t^27187899) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 27183465+1 ≤ 27187899))
  rw [pow_succ,← mul_assoc] at a
  have l : 0 < d*t^27183465 := Nat.mul_pos p (pow_pos (by omega) _)
  exact le_trans (by nlinarith only [l, big]) a

theorem FamilyRules.start [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (size : 2^(finrank ℝ E*t^27187899) < A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^20277000) (X⁻¹*Y) ∧
      invPower t 22058407 ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨B,a,b,c⟩ := h.thin s e
  have l := projected_mass big r
  have v := lt_of_lt_of_le (lt_of_le_of_lt (start_count big finrank_pos) size) c
  have u : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^71300000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ dim
  obtain ⟨X,x,Y,y,_,d,f⟩ := detect_pair big s B id (h.restrict a).safe b
    (fun U => scaledPoint P (op U*P.starProjection))
    (fun U _ => scaled_unit (lt_of_lt_of_le (by norm_num) l) U) dim u
    (Nat.lt_of_mul_lt_mul_right v)
  refine ⟨X,a x,Y,a y,d,?_⟩
  have p : 0 < tau P.starProjection := by linarith only [l]
  rw [scaled_pair,abs_mul,abs_of_pos (inv_pos.mpr p),lt_inv_mul_iff₀ p] at f
  have w : 6000001 ≤ t := by omega
  have g := invPower_gain w (by decide : 22058406 < 22058407) (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [g,f,mul_le_mul_of_nonneg_right l (invPower_pos w 22058406).le]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
