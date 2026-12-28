/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A small projection between two subspaces gives a controlled decomposition in their sum. -/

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

variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}

def Angled (P Q : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, ‖Q.starProjection x‖ ≤ (1/4)*‖x‖

theorem Angled.divide (a : Angled P Q) (h : w ∈ P ⊔ Q) :
    ∃ x ∈ P, ∃ y ∈ Q, x+y = w ∧ ‖x‖ ≤ 3*‖w‖ ∧ ‖y‖ ≤ 2*‖w‖ := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
  have f := Q.norm_starProjection_apply_le (x+y)
  rw [map_add,starProjection_eq_self_iff.mpr hy] at f
  have g := norm_sub_le (Q.starProjection x + y) (Q.starProjection x)
  rw [add_sub_cancel_left] at g
  have k := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at k
  refine ⟨x,hx,y,hy,rfl,?_⟩
  constructor <;> linarith only [g,f,k,a x hx,norm_nonneg (x+y)]

theorem proj_inner_bound (G : Submodule ℝ E) (x y : E) (hy : y ∈ G) :
    ⟪x,y⟫ ≤ ‖G.starProjection x‖*‖y‖ := by
  have g := G.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at g
  rw [sub_eq_zero.mp g]
  exact real_inner_le_norm _ _

theorem Angled.total (a : Angled P Q) (x : E) :
    ‖(P ⊔ Q).starProjection x‖ ≤ 3*‖P.starProjection x‖+2*‖Q.starProjection x‖ := by
  let V := P ⊔ Q
  let w := V.starProjection x
  have m : w ∈ V := proj_mem _ _
  rcases eq_or_ne ‖w‖ 0 with z|z
  · change ‖w‖ ≤ _
    rw [z]
    positivity
  obtain ⟨y,hy,u,hu,e,l,r⟩ := a.divide m
  have id : ⟪x,w⟫ = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (by rw [← inner_sub_left];exact V.starProjection_inner_eq_zero x w m)
  have p := mul_le_mul_of_nonneg_left l (norm_nonneg (P.starProjection x))
  have q := mul_le_mul_of_nonneg_left r (norm_nonneg (Q.starProjection x))
  have f := add_le_add ((proj_inner_bound P x y hy).trans p) ((proj_inner_bound Q x u hu).trans q)
  rw [← inner_add_right,e,id] at f
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm z))
  change ‖w‖*‖w‖ ≤ _
  linarith only [f]

end

/-! The subspace satisfying both constraints moves by at most four commutator errors. -/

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

variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}

variable (c₀ : ∀ x, P.starProjection (R₀ x) = R₀ (P.starProjection x))
  (d : ∀ x, ‖Q.starProjection (R₀ x)-R₀ (Q.starProjection x)‖ ≤ ε*‖x‖)

include c₀ d in
theorem Angled.outer (a : Angled P Q) (h : x ∈ (P ⊔ Q)ᗮ) :
    ‖(P ⊔ Q).starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  have p : P.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_left h)
  have q : Q.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_right h)
  have f := d x
  rw [q,map_zero,sub_zero] at f
  refine (a.total _).trans ?_
  rw [c₀,p,map_zero,norm_zero,mul_zero,zero_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left f (by norm_num)

include c₀ d in
theorem Angled.inner (a : Angled P Q) (ep : 0 ≤ ε) (h : x ∈ P ⊔ Q) :
    ‖(P ⊔ Q)ᗮ.starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨y,hy,u,hu,e,_,r⟩ := a.divide h
  have p : R₀ y ∈ P ⊔ Q := (show P ≤ P ⊔ Q from le_sup_left)
    (starProjection_eq_self_iff.mp (by rw [c₀,starProjection_eq_self_iff.mpr hy]))
  have q : Q.starProjection (R₀ u) ∈ P ⊔ Q :=
    (show Q ≤ P ⊔ Q from le_sup_right) (proj_mem _ _)
  have f := d u
  rw [starProjection_eq_self_iff.mpr hu,norm_sub_rev] at f
  conv_lhs => rw [← e]
  rw [map_add,map_add,starProjection_orthogonal_apply_eq_zero p,zero_add]
  have l := (P ⊔ Q)ᗮ.norm_starProjection_apply_le (R₀ u-Q.starProjection (R₀ u))
  rw [map_sub,starProjection_orthogonal_apply_eq_zero q,sub_zero] at l
  exact l.trans (f.trans ((mul_le_mul_of_nonneg_left r ep).trans_eq (by ring)))

include c₀ d in
theorem Angled.motion (a : Angled P Q) (ep : 0 ≤ ε) (x : E) :
    ‖(P ⊔ Q)ᗮ.starProjection x - R₀ ((P ⊔ Q)ᗮ.starProjection x)‖ ≤
      ‖x - R₀ x‖ + 4*ε*‖x‖ := by
  let V := P ⊔ Q
  let y := Vᗮ.starProjection x
  let w := V.starProjection x
  have eq : R₀ x = R₀ y + R₀ w := by
    rw [← map_add]
    simp only [y,w,starProjection_orthogonal_val,sub_add_cancel]
  have r := (a.outer c₀ d (proj_mem Vᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le _) (by positivity))
  have l := (a.inner c₀ d ep (proj_mem V x)).trans
    (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _) (by positivity))
  have w₀ : y - R₀ y =
      Vᗮ.starProjection (x-R₀ x)+Vᗮ.starProjection (R₀ w)-V.starProjection (R₀ y) := by
    rw [eq,map_sub,map_add,starProjection_orthogonal_val (R₀ y)]
    change y - R₀ y = y - _ + _ - _
    abel
  change ‖y - R₀ y‖ ≤ _
  rw [w₀]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (Vᗮ.norm_starProjection_apply_le _) l)) r).trans_eq ?_)
  ring

end

/-! The range of a projection on the first slot, and its movement under tensor rotation. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

def firstSpace (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

theorem first_space_apply (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    (firstSpace P F).starProjection X = firstOp P.starProjection X := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · intro y
    rw [first_apply]
    exact proj_mem _ _
  intro W h
  have c : firstOp P.starProjection W = W := by
    apply mat_injective
    ext y
    rw [first_apply,starProjection_eq_self_iff.mpr (h y)]
  rw [inner_sub_left,first_move,c,sub_self]

theorem first_space_orth (h : T₀ ∈ (firstSpace P F)ᗮ) (v : F) : mat T₀ v ∈ Pᗮ := by
  rw [← starProjection_apply_eq_zero_iff,first_space_apply] at h
  rw [← starProjection_apply_eq_zero_iff,← first_apply,h,map_zero,zero_apply]

theorem first_space_equiv (h : commError P.starProjection R₀ ≤ ε)
    (S₀ : Rot F) (X : E ⊗[ℝ] F) :
    ‖(firstSpace P F).starProjection (congrIsometry R₀ S₀ X) -
        congrIsometry R₀ S₀ ((firstSpace P F).starProjection X)‖ ≤ ε*‖X‖ := by
  rw [first_space_apply,first_space_apply,first_interchange]
  refine (first_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end

/-! Project to the intersection of the two kernels. The norm and the movement costs are uniform. -/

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

variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}

def jointPart (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :=
  (L ⊔ firstSpace P F)ᗮ.starProjection X

theorem joint_left (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    jointPart L P X ∈ Lᗮ :=
  orthogonal_le le_sup_left (proj_mem _ _)

theorem joint_right (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E)
    (X : E ⊗[ℝ] F) (v : F) : mat (jointPart L P X) v ∈ Pᗮ :=
  first_space_orth (orthogonal_le le_sup_right (proj_mem _ _)) v

theorem joint_norm (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    ‖jointPart L P X‖ ≤ ‖X‖ := norm_starProjection_apply_le _ _

theorem joint_close (g : Angled L₀ (firstSpace P F)) (X : E ⊗[ℝ] F) :
    ‖X-jointPart L₀ P X‖ ≤ 3*‖L₀.starProjection X‖ + 2*‖firstOp P.starProjection X‖ := by
  rw [jointPart,starProjection_orthogonal_val,sub_sub_cancel,← first_space_apply]
  exact g.total X

theorem joint_move (g : Angled L₀ (firstSpace P F))
    (c : ∀ x, L₀.starProjection (congrIsometry R₀ S₀ x) =
      congrIsometry R₀ S₀ (L₀.starProjection x))
    (d : commError P.starProjection R₀ ≤ ε) (X : E ⊗[ℝ] F) (en : ‖X‖ ≤ 1) :
    ‖jointPart L₀ P X - congrIsometry R₀ S₀ (jointPart L₀ P X)‖ ≤
      ‖X - congrIsometry R₀ S₀ X‖ + 4*ε := by
  have ep := (commError_nonneg _ _).trans d
  exact (g.motion c (first_space_equiv d S₀) ep X).trans
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) en))

end

/-! Uniform space for pair insertions and first-slot projections over the full range of orders. -/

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

theorem FieldData.rank_ratio (z : FieldData t p s B J K η) (rank : finrank ℝ P ≤ t^70405000) :
    1000000 * (finrank ℝ P:ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 1000000*finrank ℝ P ≤ finrank ℝ E :=
    (Nat.mul_le_mul (by omega : 1000000 ≤ t) rank).trans ((pow_succ' _ _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le))
  exact_mod_cast a

omit [DecidableEq Ω] in
theorem FieldData.insertion_cost (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^12992000) :
    2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    1000000 * (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 6000001 ≤ t := by omega
  have units : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have n : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4 * power t 12992000 := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul units (Nat.cast_le.mpr ord) (Nat.cast_nonneg _) (by norm_num)
  have m := (power_gain a (by decide : 12992000 < 12992001)
    (by norm_num : (4000000:ℝ) ≤ 6000001))
  have bound : 1000000*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 12992001 := by
    linarith only [m,n]
  have lower : power t 70479000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  refine ⟨Real.le_sqrt_of_sq_le ?_,bound.trans ((power_mono a (by decide)).trans lower)⟩
  have s₀ : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 12992001 :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans bound
  refine (pow_le_pow_left₀ (by positivity) s₀ 2).trans ?_
  rw [sq,power_mul]
  exact (power_mono a (by decide)).trans lower

end

/-! On the insertion subspace the first-slot restriction has very small norm. -/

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

omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_cap (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^12992000) (rank : finrank ℝ P ≤ t^70405000)
    (h : T₀ ∈ inserts b₀ c₀ J K) :
    ‖firstOp P.starProjection T₀‖ ≤ (1/64)*‖T₀‖ := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨b,x⟩ := z.insertion_cost ord
  have w := insertion_rank b₀ c₀ z.units d b P T₀ h
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  refine w.trans ?_
  have l : (4*(finrank ℝ P:ℝ)+Fintype.card (Ω × UnitIndex J K))*2 ≤
      (finrank ℝ E:ℝ)*(1/64:ℝ)^2 := by linarith only [x,a,dp]
  rw [mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_angle (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^12992000) (rank : finrank ℝ P ≤ t^70405000)
    (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Angled (inserts b₀ c₀ J K) (firstSpace P F) := by
  intro T h
  rw [first_space_apply]
  exact (z.insertion_cap ord rank h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem FieldData.projection_cap (z : FieldData t p s B J K η)
    (rank : finrank ℝ P ≤ t^70405000)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) :
    ‖firstOp P.starProjection T₀‖ ≤ 1/64 := by
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt z.high)
  rw [marginal_norm] at flat
  apply le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) (first_rank P T₀) 2).trans ?_)
    (by norm_num)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_left _ dp
  linarith only [a,dp,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ P))]

end

/-! Read an abstract tensor in any fixed orthonormal coordinates of the tail. -/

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

def readRows (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F)
    (l : Ω → D₀) := mat X (c₀ l)

omit [DecidableEq D₀] [Nonempty D₀]
    [DecidableEq (Rot E)] in
theorem read_energy (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) : ∑ l, ‖readRows c₀ X l‖^2 = ‖X‖^2 := (pair_norm c₀ X).symm

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem read_cov (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) :
    mat (raw (readRows c₀ X)) = marginal X := by
  rw [← pack_cov c₀]
  exact congrArg marginal (rebuild c₀ X)

omit [Nonempty D₀] in
theorem read_steady (move : InPlace b₀ c₀ u B T₀ ε) :
    Steady (relatives u B) b₀ (readRows c₀ T₀) (2*ε) := by
  intro V hv
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (move V hv)) (by norm_num)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have r : pack c₀ (readRows c₀ T₀) = T₀ := rebuild c₀ T₀
  unfold motion
  rw [displacement,← displacement b₀ c₀,r]

end

/-! A residual of norm at least two thirds remains spread after a small correction. -/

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

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem spread_after (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (mass : 2/3 ≤ ‖T₀‖) (flat : (r:ℝ)*‖marginal T₀‖ ≤ 1/8)
    (err : ‖T₀-Y₀‖ ≤ 1/8) :
    Spread r (mat (raw (readRows c₀ Y₀))) := by
  let x := readRows c₀ T₀
  let y := readRows c₀ Y₀
  have a : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8 := by unfold x; rwa [read_cov]
  have e : ∑ l, ‖x l-y l‖^2 ≤ 1/64 := by
    have f := pow_le_pow_left₀ (norm_nonneg _) err 2
    rw [pair_norm c₀] at f
    simp only [map_sub,sub_apply] at f
    exact f.trans (by norm_num)
  have m : 4/9 ≤ ∑ l, ‖x l‖^2 := by
    rw [show x = readRows c₀ T₀ from rfl,read_energy]
    exact (by norm_num : (4:ℝ)/9 ≤ (2/3:ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) mass _)
  intro f v h
  have l := (trace_little f v x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans a)
  have b := raw_total x f
  rw [← sum_add_sum_compl v] at b
  change 1/8 ≤ ∑ l ∈ vᶜ, ⟪mat (raw y) (f l),f l⟫
  linarith only [l,b,m,e,trace_shift f vᶜ x y]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
