/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtySixthSampling
public import PowerGap.PacePhaseAverage
public import PowerGap.PaceSphericalCode
public import PowerGap.PaceSpectralMinor

/-! FrontThirtySixthResidualSpread -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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

theorem FieldData.rank_ratio (z : FieldData t p s B J K η) (rank : finrank ℝ P ≤ t^74575000) :
    1000000 * (finrank ℝ P:ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 1000000*finrank ℝ P ≤ finrank ℝ E :=
    (Nat.mul_le_mul (by omega : 1000000 ≤ t) rank).trans ((pow_succ' _ _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le))
  exact_mod_cast a

omit [DecidableEq Ω] in
theorem FieldData.insertion_cost (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13343000) :
    2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    1000000 * (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 6000001 ≤ t := by omega
  have units : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have n : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4 * power t 13343000 := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul units (Nat.cast_le.mpr ord) (Nat.cast_nonneg _) (by norm_num)
  have m := (power_gain a (by decide : 13343000 < 13343001)
    (by norm_num : (4000000:ℝ) ≤ 6000001))
  have bound : 1000000*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 13343001 := by
    linarith only [m,n]
  have lower : power t 74649000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  refine ⟨Real.le_sqrt_of_sq_le ?_,bound.trans ((power_mono a (by decide)).trans lower)⟩
  have s₀ : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 13343001 :=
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
    (ord : Fintype.card Ω ≤ t^13343000) (rank : finrank ℝ P ≤ t^74575000)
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
    (ord : Fintype.card Ω ≤ t^13343000) (rank : finrank ℝ P ≤ t^74575000)
    (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Angled (inserts b₀ c₀ J K) (firstSpace P F) := by
  intro T h
  rw [first_space_apply]
  exact (z.insertion_cap ord rank h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem FieldData.projection_cap (z : FieldData t p s B J K η)
    (rank : finrank ℝ P ≤ t^74575000)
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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthLowFit -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The projection to harmonic tensors supported off the selected space preserves spread and near invariance. -/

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

omit [Nonempty D₀] in
theorem Selected.stable_inserts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (b₀ : OrthonormalBasis D₀ ℝ E)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    BlockStable b₀ c₀ u B (inserts b₀ c₀ J K) :=
  inserts_stable b₀ c₀ (fun _ h => z.left _ (d.sub.1 h)) (fun _ h => z.right _ (d.sub.1 h))

omit [Nonempty D₀] in
theorem Selected.joint_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13343000)
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      Spread (t^74575000) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e

end

/-! Low-order tensors with small insertion defect and a flat first marginal have norm below two thirds. -/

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

theorem Selected.joint_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (fee : 4*ε ≤ pairScale t * rankTime t k η i) :
    2*(ε+4*rankTime t k η i) ≤ pairScale t*rankTime t k η i := by
  have p := (d.time_cost z stop).1
  linarith only [fee,p,mul_le_mul_of_nonneg_right (pair_room z.big).1 p]

variable [Finite I]

theorem Selected.low_residual (d : Selected t k (t^75009700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1) (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε)
    (fee : 4*ε ≤ pairScale t*rankTime t k η i) :
    ‖T₀‖ ≤ 2/3 := by
  by_contra! h
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13343000))
  obtain ⟨x,l,s,f,m,g⟩ := d.joint_tensor z o h.le en flat defect move
  exact d.no_harmonic z stop ext fix al l s f
    (m.relax (d.joint_price z (by omega) fee)) ord g

end

/-! A projection bound on insertions controls the insertion defect after a cut of a harmonic tensor. -/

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

theorem slot_defect (h : ∀ X ∈ L₀, ‖firstOp P.starProjection X‖ ≤ (1/64)*‖X‖)
    (harm : T₀ ∈ L₀ᗮ) (en : ‖T₀‖ ≤ 1) :
    ‖L₀.starProjection (firstOp Pᗮ.starProjection T₀)‖ ≤ 1/64 := by
  let X := firstOp Pᗮ.starProjection T₀
  let H := L₀.starProjection X
  have m : H ∈ L₀ := proj_mem _ _
  have e : ⟪X,H⟫ = ‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have w := L₀.starProjection_inner_eq_zero X H m
    rw [inner_sub_left] at w
    exact sub_eq_zero.mp w
  have z : ⟪T₀,H⟫ = 0 := (mem_orthogonal' _ _).mp harm H m
  have f : ‖H‖^2 = ⟪T₀,-firstOp P.starProjection H⟫ := by
    rw [← e,show X = firstOp Pᗮ.starProjection T₀ from rfl,first_orth,inner_sub_left,z,first_move,inner_neg_right,zero_sub]
  have l := (real_inner_le_norm T₀ (-firstOp P.starProjection H)).trans
    (mul_le_of_le_one_left (norm_nonneg _) en)
  rw [norm_neg,← f] at l
  change ‖H‖ ≤ 1/64
  rcases (norm_nonneg H).eq_or_lt with q|q
  · rw [← q];norm_num
  exact le_of_mul_le_mul_right (by rw [← sq];exact l.trans (h H m)) q

end

/-! Polynomial costs of one covariance cut fit inside the factor at index five. -/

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

theorem poly_under {n k j : ℕ} (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : (n:ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have v : n ≤ (2:ℕ)^(t^j) := by
    refine bound.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le k).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ l).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast v

theorem cut_factor {n : ℕ} (big : 120000000 ≤ t) (dim : n ≤ t^74767000) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have g : 6000001 ≤ t := by omega
  have d : (n:ℝ) ≤ B := poly_under big dim
    ((by omega : 74767000 ≤ t).trans (Nat.le_self_pow (by decide) t)) (by decide)
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big g 4 (by decide))
  have k := pow_le_pow_left₀ (Nat.cast_nonneg _) d 4
  refine le_trans ?_ (tower_raise g (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem cut_flat [FiniteDimensional ℝ F] {d : ℕ} (X : E ⊗[ℝ] F) (a : √(d:ℝ)*‖mat X‖ ≤ 3/2) :
    (d:ℝ)*‖marginal X‖ ≤ 100 := by
  have u := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← marginal_norm] at u
  exact u.trans (by norm_num)

end

/-! One extraction and a contracting remainder. The same lemma will serve at small and large orders. -/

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

def ResidualBound (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (μ : ℝ) :=
  ∀ T, ‖T‖ ≤ 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 100 →
    ‖L.starProjection T‖ ≤ 1/64 → InPlace b₀ c₀ u B T μ → ‖T‖ ≤ 2/3

def Removal (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (C : Submodule ℝ E)
    (t : ℕ) (μ δ : ℝ) :=
  ∀ ⦃T ε⦄, ‖T‖ ≤ 1 → InPlace b₀ c₀ u B T ε → 0 ≤ ε → tower t 5*ε ≤ μ →
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b₀ c₀ u B H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b₀ c₀ u B W (tower t 5*ε/4) ∧
      ‖firstOp Cᗮ.starProjection (T-H-W)‖ ≤ δ

omit [Nonempty D₀] in
theorem FieldData.one_removal {μ ρ : ℝ} (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^101762800)))
    (ord : Fintype.card Ω ≤ t^13343000)
    (st : BlockStable b₀ c₀ u B (inserts b₀ c₀ J K))
    (res : ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) μ)
    (cap : Captures (relatives u B) id (t^74575000) ρ δ C)
    (dp : 0 ≤ δ) (pay : μ ≤ ρ) (room : ρ ≤ η*tower t 26982280) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t μ δ := by
  intro T ε en fix ep cost
  let L := inserts b₀ c₀ J K
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans en
  have zf : InPlace b₀ c₀ u B Z ε := (st.orth b₀ c₀).project b₀ c₀ fix
  have sm := mul_le_mul_of_nonneg_right (cut_factor z.big z.dim) ep
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ ρ := by
    refine le_trans ?_ (cost.trans pay)
    linarith only [sm,ep,mul_nonneg (pow_nonneg (Nat.cast_nonneg (finrank ℝ E)) 4) ep]
  have rp := z.room.2.2.1
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b₀ c₀)
    zn (z.rigid _ keep) ((Nat.zero_le _).trans_lt z.high) (by omega) zf (ok.trans room)
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b₀ c₀ u B W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have o : ‖L.starProjection W‖ ≤ 1/64 :=
    slot_defect (fun _ h => z.insertion_cap ord rank.le h) (proj_mem Lᗮ T) zn
  have wn : ‖W‖ ≤ 2/3 := res W ((first_contract _ _).trans zn)
    (cut_flat W flat) o (fun V hV => (w V hV).trans (by
      linarith only [cost,mul_nonneg (tower_pos t 5).le ep]))
  refine ⟨L.starProjection T,W,proj_mem L T,(L.norm_starProjection_apply_le T).trans en,
    st.project b₀ c₀ fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := (starProjection_orthogonal_val _).symm
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  exact (first_capture cap rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end

/-! Iterate the extraction with an abstract price and tolerance, following PowerGap.ManyRemovals. -/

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

omit [Nonempty D₀] in
theorem Removal.repeat {μ : ℝ} {T : E ⊗[ℝ] F}
    (step : Removal b₀ c₀ u B L₀ Q t μ δ)
    (big : 6000001 ≤ t) (dp : 0 ≤ δ)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b₀ c₀ u B T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ μ) :
    ∃ H ∈ L₀, ‖H‖ ≤ 3 ∧ InPlace b₀ c₀ u B H ((tower t 5)^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*δ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,L₀.zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) dp))
  | succ q ih =>
    let B₁ := tower t 5
    have bigB : 3 ≤ B₁ := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    have bp : 1 ≤ B₁ := tower_one _ _
    have pos : 0 < B₁ := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B₁*ε ≤ B₁^q*(B₁*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := step
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b₀ c₀ u B ((3/2:ℝ) • W) (B₁*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b₀ c₀ V W‖ ≤ B₁*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,L₀.add_mem h (L₀.smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B₁^q*(B₁*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,dp,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]

end

/-! The selected projection can be used for all the bounded-order removal steps. -/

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

theorem Selected.capture_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    pairScale t*rankTime t k η i /4 ≤ rankStep t*rankTime t k η i ∧
    rankStep t*rankTime t k η i ≤ η*tower t 26982280 := by
  have m := z.big
  obtain ⟨l,_,e,g⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have x : pairScale t ≤ rankStep t :=
    tower_mono (by omega) (by decide)
  have a := (pair_room z.big).1
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right x l,mul_le_mul_of_nonneg_right a l,l],
    (wide_budget z.big l).1.trans (e.trans g)⟩

variable [Finite I]

theorem Selected.low_removal (d : Selected t k (t^75009700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t
      (pairScale t*rankTime t k η i/4) (localError t) := by
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13343000))
  have pay := d.capture_price z (by omega)
  intro T ε en mov ep cost
  refine z.one_removal (d.keep z.room.1 le_rfl d.same) o (d.stable_inserts z b₀ c₀) ?_
    ext.cap (by unfold localError rankStep;have := tower_pos t 100000;positivity) pay.1 pay.2 en mov ep cost
  intro X n f a m
  exact d.low_residual z stop ext fix al ord n f a m (by linarith)

end

/-! Explicit geometric iteration lengths for a small reduced covariance. -/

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

theorem repeat_price {j : ℕ} (big : 120000000 ≤ t) :
    (tower t 5)^(2*t^j) ≤ tower t (j+6) := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  have a : 5+j+1 = j+6 := by omega
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (5+j)).symm.le.trans (by rw [a])))

theorem repeat_decay (t j : ℕ) : (2/3:ℝ)^(2*t^j) ≤ (tower t j)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem repeat_fit (big : 120000000 ≤ t) (p : 0 ≤ ε) :
    (tower t 5)^(2*t^10)*(tower t 20*ε) ≤ pairScale t * ε/4 := by
  have a : 6000001 ≤ t := by omega
  have r := (repeat_price (j:=10) big).trans (tower_mono a (by decide : 10+6 ≤ 20))
  have q := tower_pos t 20
  have w : 4 ≤ tower t 20 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ p
  refine le_trans ?_ (tower_raise a (by decide : 20 < 100) (by omega : 3 ≤ t))
  rw [pow_succ (tower t 20) 2,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right r q.le) w (by norm_num) (by positivity)

theorem repeat_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ 3*localError t+(2/3:ℝ)^(2*t^10) ≤ 2*(tower t 10)⁻¹ := by
  have a : 6000001 ≤ t := by omega
  have p := tower_pos t 10
  have m : 18*tower t 10 ≤ rankStep t := by
    refine le_trans ?_ (tower_raise a (by decide : 10 < 100000) (by omega : 2 ≤ t))
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (18:ℝ) ≤ 80000).trans (tower_big a _ (by decide))) p.le
  have q := (by positivity : 0 < 18*tower t 10).trans_le m
  have r := one_div_le_one_div_of_le (by positivity : 0 < 18*tower t 10) m
  rw [one_div,one_div,mul_inv] at r
  unfold localError
  exact ⟨by positivity,by linarith only [repeat_decay t 10,r]⟩

end

/-! A bounded-order tensor is approximated after projection by an element of the insertion subspace. -/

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

theorem Selected.low_fit (d : Selected t k (t^75009700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1)
    (move : InPlace b₀ c₀ u B T₀ (tower t 20 * rankTime t k η i)) :
    ∃ H ∈ inserts b₀ c₀ J K, ‖firstOp Cᗮ.starProjection (T₀-H)‖^2 ≤ (tower t 10)⁻¹ := by
  have h := d.low_removal z stop ext fix al ord c₀
  have e := (d.time_cost z (by omega)).1
  have g := z.big
  have a : 6000001 ≤ t := by omega
  obtain ⟨p,q⟩ := repeat_small z.big
  obtain ⟨H,hH,_,_,w⟩ := h.repeat a p en move (mul_nonneg (tower_pos _ _).le e) _
    (repeat_fit z.big e)
  refine ⟨H,hH,(pow_le_pow_left₀ (norm_nonneg _) (w.trans q) 2).trans ?_⟩
  have m : 4 ≤ tower t 10 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  have y := tower_pos t 10
  rw [mul_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) y]
  nlinarith only [mul_le_mul_of_nonneg_right m y.le]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthAddedFee -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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

theorem Selected.masked_bound (d : Selected t k (t^75009700) s B J K η i u P)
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
    (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13343000)))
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

theorem Selected.small_tests (d : Selected t k (t^75009700) s B J K η i u P)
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

theorem Selected.many_tests (d : Selected t k (t^75009700) s B J K η i u P)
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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewUniform -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! A uniform bound for the marked terms. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z q : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem uniform_weight {r : ℝ}
    (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r)
    (p : 0 ≤ β) (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight (2*β) (omitOne i (incident b J K q T i)) ≤ 2*β*(r*1) := by
  have part : ∀ B, up (owed b J K q T i) B ≤ (r/256)*CutGram.dust 0 B := by
    intro B
    refine (fee B).trans (le_mul_of_one_le_right (by positivity) ?_)
    simp only [CutGram.dust,pow_zero,inv_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  have v := weight_le (by positivity : 0 ≤ 2*β) part
  rw [weight_mul,weight_dust,pow_zero,inv_one,mul_one] at v
  rw [← down_owed,down_weight]
  refine mul_le_mul_of_nonneg_left (v.trans ?_) (by positivity)
  have e := absorb_exp p 1 (by simpa using budget : (Fintype.card I:ℝ)*β ≤ ((1:ℕ):ℝ))
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ r/256)).trans (by linarith)

theorem uniform_marked_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r : ℝ} (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r) (p : 0 ≤ β)
    (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*(1:ℝ))) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*CutGram.weight β (mark i (values q T))) +
        2*CutGram.weight (2*β) (surplus (values q T))) + CutGram.weight β (CutGram.dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    (uniform_weight fee rp p budget)
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)
end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewClose -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Closing the weighted sum with an estimate uniform over all sets. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem close_uniform [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K z H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    {r : ℝ} (fee : ∀ B, up (owed b J K z T i) B ≤ (4*((r+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2)/256)
    (budget : (Fintype.card I:ℝ)*β ≤ 1)
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) r η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * CutGram.weight β (surplus (mark i (values z T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨_,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := uniform_marked_sum s pos g norm err fee (by positivity) p budget
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos z T)))) w (by norm_num : (1:ℝ) ≤ 3)
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v
end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewTransfer -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Estimate the sum after projecting the output in the smaller tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {q : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem transfer_fee {W : (I → D) → ℝ} [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    {u : ℝ} (w : Finset D) (price : ∀ v, area (clipped w (colours b J K v)) ≤ u)
    (eq : ∀ j, j ≠ i → ∀ B v,
      pureCut q B (CutGram.compress (clipped q (colours b J K v)) i j T) =
      pureCut q B (CutGram.compress (clipped w (colours b J K v)) i j W)) :
    ∀ B, up (owed b J K q T i) B ≤ (4*(u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2)*pureCut q B W := by
  intro B
  by_cases h : i ∈ B
  · have z : up (owed b J K q T i) B = 0 :=
      sum_eq_zero fun j _ => by rw [owed,ite_eq_left (mem_insert_of_mem h)]
    rw [z]
    exact mul_nonneg (by positivity) (cut_nonneg _ _ _)
  let a : Vacant B := ⟨i,h⟩
  have v (k : UnitIndex J K) :
      ∑ j ∈ univ.erase a,
        pureCut q B (CutGram.compress (clipped q (colours b J K k)) i j.val T) ≤
          (u+(Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*pureCut q B W := by
    apply le_trans _ (vacant_frame q B W a _ (by positivity) (price k) (clip_cost b s pos k w))
    exact (sum_congr rfl fun j hj => eq j.val (fun e => (mem_erase.mp hj).1 (Subtype.ext e)) B k).le
  have r := sum_le_sum (s := univ) (fun k _ => v k)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  rw [up_owed b J K q T a,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_right (small_colours J K)
    (mul_nonneg (sq_nonneg _) (cut_nonneg _ _ _)))
end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewCharge -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The exceptional part of the output is the only contribution. -/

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
theorem keep_marked (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j
        (scalars b₀ ((extra P C).starProjection ∘ x)) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases e : k ∈ z₀ᶜ ∩ z₁
  · have f : b₀ k ∈ extra P C := ⟨g.left _ (mem_inter.mp e).2,
      a.right _ (mem_compl.mp (mem_inter.mp e).1)⟩
    simp only [scalars, Function.update_of_ne (Ne.symm hj), Function.update_self,
      Function.comp_apply,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr f]
  simp [clipped,gate,e]

theorem output_charge [Nonempty D₀] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (a : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : HarmAt b₀ J K (scalars b₀ x) none) (B : Finset (Option Ω)) :
    up (owed b₀ J K z₀ (scalars b₀ x) none) B ≤
      4*(((z₀ᶜ ∩ z₁).card + Fintype.card (Option Ω):ℝ)*(finrank ℝ E:ℝ)⁻¹)^2 *
        (∑ j, ‖(extra P C).starProjection (x j)‖^2)^2 := by
  let W := scalars b₀ ((extra P C).starProjection ∘ x)
  rw [add_mul]
  have p := cut_energy z₀ B W
  dsimp only [W] at p
  rw [scalar_energy] at p
  refine le_trans (transfer_fee s pos (z₀ᶜ ∩ z₁) (fun v => clip_area b₀ s pos v _) ?_ B)
    (mul_le_mul_of_nonneg_left p (by positivity))
  intro j hj B v
  rw [cancel_blocks s (show Aligned b₀ z₀ (forbidden J K C) by rwa [cc]) v none j _ (harm j hj v),cut_neg,
    smaller_trace s (show Aligned b₀ z₁ (forbidden J K P) by rwa [pc]) (by rwa [pc]) z₀ v hj,
    keep_marked a g v hj]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewFlat -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! An output energy bound surviving the joint orthogonal projection. -/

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

omit [Nonempty D₀] [DecidableEq (Rot E)] [DecidableEq D₀] in
theorem joint_flat (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (a : Angled (inserts b₀ c₀ J K) (firstSpace P F))
    (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) (C : Submodule ℝ E) :
    (finrank ℝ E:ℝ) *
      ∑ u, ‖(extra P C).starProjection (readRows c₀ (jointPart (inserts b₀ c₀ J K) P T₀) u)‖^2 ≤
    400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω) := by
  let L := inserts b₀ c₀ J K
  let G := L ⊔ firstSpace P F
  let H := extra P C
  obtain ⟨v,hv,w,hw,e,h,_⟩ := a.divide (proj_mem G T₀)
  have ew : firstOp H.starProjection w = 0 := by
    apply mat_injective
    ext u
    rw [first_apply,map_zero,zero_apply]
    exact (starProjection_apply_eq_zero_iff _).mpr
      ((orthogonal_le (show H ≤ Pᗮ from inf_le_left)) (by simpa using (hw u : mat w u ∈ P)))
  have ey : firstOp H.starProjection (jointPart L P T₀) =
      firstOp H.starProjection T₀ - firstOp H.starProjection v := by
    rw [jointPart,starProjection_orthogonal_val,← e,← first_space_apply,map_sub,map_add,
      first_space_apply,first_space_apply,first_space_apply,ew,add_zero]
  have ea : (finrank ℝ E:ℝ)*‖firstOp H.starProjection T₀‖^2 ≤ 100*(finrank ℝ H:ℝ) := by
    rw [marginal_norm] at flat
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (first_rank H T₀) 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ H))]
  have vb : ‖v‖ ≤ 3 := by
    have f := (G.norm_starProjection_apply_le T₀).trans en
    exact h.trans (by linarith only [f])
  have ev : (finrank ℝ E:ℝ)*‖firstOp H.starProjection v‖^2 ≤
      72*((finrank ℝ H:ℝ)+Fintype.card Ω) := by
    refine (insertion_rank b₀ c₀ jk pos small H v hv).trans ?_
    have s : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4*(Fintype.card Ω:ℝ) := by
      rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (small_colours J K) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) vb 2) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity)).trans ?_
    linarith only [s]
  change (finrank ℝ E:ℝ)*_ ≤ 400*((finrank ℝ H:ℝ)+Fintype.card Ω)
  have er : ∑ u, ‖H.starProjection (readRows c₀ (jointPart L P T₀) u)‖^2 =
      ‖firstOp H.starProjection T₀ - firstOp H.starProjection v‖^2 := by
    rw [← ey,pair_norm c₀]
    exact sum_congr rfl fun i _ => by rw [first_apply]; rfl
  refine (congrArg ((finrank ℝ E:ℝ) * ·) er).le.trans ?_
  have nr := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (firstOp H.starProjection T₀) (firstOp H.starProjection v)) 2
  have b := sq_nonneg (‖firstOp H.starProjection T₀‖-‖firstOp H.starProjection v‖)
  have p := Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)
  linarith only [ea, ev, mul_le_mul_of_nonneg_left nr p, mul_nonneg p b,
    Nat.cast_nonneg (α:=ℝ) (finrank ℝ H), Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewPrice -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The extra gain from the energy of the projected tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem smaller_cost {d r c j R e : ℝ} (dp : 0 < d) (cn : 0 ≤ c) (jn : 0 ≤ j)
    (en : 0 ≤ e) (cr : c ≤ r) (jr : j ≤ r) (flat : d*e ≤ 400*(r+j))
    (room : 25600*r^2 ≤ d*R) :
    4*((c+j)*d⁻¹)^2*e^2 ≤ (4*((R+j)*d⁻¹)^2)/256 := by
  have rp := jn.trans jr
  have a : 16*((c+j)*e) ≤ R+j := by
    apply le_of_mul_le_mul_left _ dp
    have h := mul_le_mul_of_nonneg_left flat (add_nonneg cn jn)
    have w := mul_le_mul (add_le_add cr jr) (add_le_add le_rfl jr)
      (add_nonneg rp jn) (add_nonneg rp rp)
    linarith only [h,w,room,mul_nonneg dp.le jn]
  have b := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right a
    (by positivity : 0 ≤ d⁻¹)) 2
  linarith only [b]

theorem rank_room {d r b t : ℕ} (big : 6000001 ≤ t) (dim : power t b ≤ (d:ℝ))
    (room : r+r < b+27000000) :
    25600*(power t r)^2 ≤ (d:ℝ)*power t 27000000 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right dim (power_pos big _).le)
  rw [sq,power_mul,power_mul]
  exact power_gain big room (by norm_num)

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRenewTensor -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The tensor used in the high-order estimate, with an extra bound. -/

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

omit [Nonempty D₀] in
theorem Selected.flat_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13343000)
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      (∀ C : Submodule ℝ E, (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
        400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω)) ∧
      Spread (t^74575000) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  · exact joint_flat z.units ((Nat.zero_le _).trans_lt z.high) (z.insertion_cost ord).1 a en flat
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e
end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthFullRemoval -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The weighted recursion with the strengthened harmonic inequality supplied separately. Adapted from CutGram.close. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem close_with_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K z H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    {r : ℝ} (fee : Fee b J K z T i (4*((r+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2))
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) r η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * CutGram.weight β (surplus (mark i (values z T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨x,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := marked_sum s pos g norm err fee p
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos z T)))) w x
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v

end

/-! Tail of the weighted recurrence at cutoff t⁴. Adapted from CutGram.tier_tail. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem dim_ceiling (big : 120000000 ≤ t) (dim : d ≤ t^74767000) :
    (d:ℝ) ≤ tower t 3 :=
  poly_under big dim ((by omega : 74767000 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)

theorem growing_tail [Fintype I] (big : 120000000 ≤ t) (dim : d ≤ t^74767000)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ 1) :
    (d:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) (t^4)) ≤ invPower t 1500 := by
  have h : 6000001 ≤ t := by omega
  rw [invPower,weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos h _),one_mul]
  have f := absorb_exp p (t^3) (cost.trans (power_one h 3))
  have e : power t 1500 ≤ tower t 3 :=
    dim_ceiling big (Nat.pow_le_pow_right (by omega) (by decide))
  have w := dim_ceiling big dim
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos h _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t 3 * (tower t 3)^8 * tower t 3 ≤ tower t 4
  rw [← pow_succ',← pow_succ]
  exact tower_raise h (by decide) (by omega)

theorem growing_dust (big : 120000000 ≤ t) (dim : d ≤ t^74767000) :
    2*(tower t 10)⁻¹ ≤ ((2:ℝ)^(t^4))⁻¹ ∧ (d:ℝ)*(2*(tower t 10)⁻¹) ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have m : 2 ≤ tower t 4 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big h _ (by decide))
  have a : 2*(tower t 10)⁻¹ ≤ (tower t 4)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))
  have w := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 4))
  exact ⟨a,(mul_le_mul w a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩

end

/-! Bounding the terms in the weighted recursion by powers of the parameter. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_price (big : 120000000 ≤ t)
    (dim : t^74649000 ≤ d) (ord : j ≤ t^13343001) (rank : r ≤ t^27000000)
    (p : 0 ≤ β) (b : β ≤ invPower t 13358000) :
    Ledger (t^4) β d j r (invPower t 1500) ∧ (j:ℝ)*β ≤ 1 ∧ j ≤ d := by
  have h : 6000001 ≤ t := by omega
  have u : 0 < t := by omega
  have e : (d:ℝ)⁻¹ ≤ invPower t 74649000 :=
    inv_anti₀ (power_pos h _) (Nat.cast_le.mpr dim)
  have c : (j:ℝ) ≤ power t 13343001 := Nat.cast_le.mpr ord
  have g : (r:ℝ)+j ≤ power t 27000001 := by
    have x : (r:ℝ) ≤ power t 27000000 := Nat.cast_le.mpr rank
    have y := c.trans (power_mono h (by decide : 13343001 ≤ 27000000))
    linarith only [x,y,power_gain h (by decide : 27000000 < 27000001)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have l : (j:ℝ)*β ≤ 1 :=
    (mul_le_mul c b p (power_pos h _).le).trans
      ((power_inv_bound h (by decide : 13343001+1500 ≤ 13358000)).trans (invPower_one h _))
  have dp : 0 < d := (pow_pos u _).trans_le dim
  refine ⟨⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),p,by exact_mod_cast dp,
    Nat.cast_nonneg _, (invPower_tiny h (by decide)).trans (by norm_num),?_,?_,?_⟩,l,
      ord.trans ((Nat.pow_le_pow_right u (by decide)).trans dim)⟩
  · refine (mul_le_mul c (pow_le_pow_left₀ p b 2) (sq_nonneg _) (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by decide)
  · exact (mul_le_mul l e (by positivity) zero_le_one).trans
      (by rw [one_mul]; exact invPower_mono h (by decide))
  · have y := pow_le_pow_left₀ (by positivity) g 2
    refine (mul_le_mul (mul_le_mul b y (sq_nonneg _) (invPower_pos h _).le) e
      (by positivity) (mul_nonneg (invPower_pos h _).le (sq_nonneg _))).trans ?_
    rw [power_pow,mul_comm (invPower _ _),mul_assoc,invPower_mul]
    exact power_inv_bound h (by decide)

end

/-! Probe count for the full test, and conversion back to its variance threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_probes (big : 120000000 ≤ t) (ord : j ≤ t^13343000) :
    4*j ≤ t^13373000 ∧ j*t^13373000 ≤ t^27187000 ∧
    j+1 ≤ t^13343001 := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)

  · rw [show (13343001:ℕ)=13343000+1 by decide,pow_succ']
    have v : 0 < t^13343000 := by positivity
    have m := Nat.mul_le_mul_right (t^13343000) (by omega : 2 ≤ t)
    omega

theorem growing_rate (big : 120000000 ≤ t) :
    0 ≤ 2/power t 13373000 ∧ 2/power t 13373000 ≤ invPower t 13358000 ∧
    10000000*invPower t 1500 ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have v := power_pos h 13373000
  refine ⟨by positivity,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact invPower_gain h (by decide) (by norm_num)
  · have w : 10000000 ≤ (t:ℝ) := by exact_mod_cast (by omega : 10000000 ≤ t)
    have e : 10000000 ≤ power t 1 := by simpa [power] using w
    exact (mul_le_mul_of_nonneg_right e (invPower_pos h _).le).trans
      (power_inv_bound h (by decide))

end

/-! From tested covariances to the sign bound at the full order. -/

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

variable {z₁ : Finset D₀}

theorem FieldData.growing_sum (z : FieldData t p s B J K η)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (rank : finrank ℝ (extra P C) ≤ t^47822000)
    (ord : Fintype.card Ω ≤ t^13343000)
    (en : ∑ j, ‖x j‖^2 ≤ 1) (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (flat : (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
      400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω))
    (test : Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ (scalars b₀ x)) :
    (finrank ℝ E:ℝ)*signLoss (power t 13373000) z₀ (Cᗮ.starProjection ∘ x) ≤
      invPower t 517 := by
  have pos := (Nat.zero_le _).trans_lt z.high
  have size : Fintype.card (Option Ω) ≤ t^13343001 := by
    rw [Fintype.card_option]
    exact (growing_probes z.big ord).2.2
  have count := (aligned_extra_count al g).trans rank
  have r := output_charge z.units pos pc cc al g support (scalar_harmonic b₀ x harm)
  let d := (finrank ℝ E:ℝ)
  let j := (Fintype.card (Option Ω):ℝ)
  let A := power t 47822000
  let R := power t 27000000
  have h : 6000001 ≤ t := le_trans (by decide) z.big
  have ord₀ : (Fintype.card Ω:ℝ) ≤ j := by
    dsimp only [j]; rw [Fintype.card_option]; exact_mod_cast Nat.le_succ _
  have add : (finrank ℝ (extra P C):ℝ) ≤ A := Nat.cast_le.mpr rank
  have ce : ((z₀ᶜ ∩ z₁).card:ℝ) ≤ A := Nat.cast_le.mpr count
  have je : j ≤ A := Nat.cast_le.mpr (size.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have fee (S : Finset (Option Ω)) :
      up (owed b₀ J K z₀ (scalars b₀ x) none) S ≤ 4*((R+j)*d⁻¹)^2/256 := by
    refine (r S).trans (smaller_cost (Nat.cast_pos.mpr pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) ce je (flat.trans (mul_le_mul_of_nonneg_left (add_le_add add ord₀) (by norm_num)))
      (rank_room h (b:=74649000) (Nat.cast_le.mpr z.high.le) (by decide)))
  obtain ⟨p,b,y⟩ := growing_rate z.big
  obtain ⟨l,c,w⟩ := growing_price z.big z.high.le size le_rfl p b
  obtain ⟨low,small⟩ := growing_dust z.big z.dim
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have v := close_uniform z.units pos test norm low w fee c l small (growing_tail z.big z.dim p c)
  exact (mul_le_mul_of_nonneg_left (option_sum b₀ x p al) (Nat.cast_nonneg _)).trans (v.trans y)

end

/-! The growing-order exclusion on a common pair of aligned spaces. -/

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

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.high_residual (d : Selected t k (t^75009700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (ord : Fintype.card Ω ≤ t^13343000) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) (rankTime t k η i) := by
  intro T en flat defect move
  by_contra! h
  obtain ⟨x,l,su,f,m,o,w⟩ := d.flat_tensor z ord h.le en flat defect move
  obtain ⟨pos,pa,ta,ti,cl⟩ := d.time_cost z (by omega)
  have tp := z.room.1
  have big := z.big
  have bound := mul_le_mul_of_nonneg_right
    (tower_big (by omega : 6000001 ≤ t) 20 (by decide)) pos
  have m₁ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      tower t 20*rankTime t k η i by linarith only [bound,pos])
  have m₂ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      pairScale t * rankTime t k η i by
    linarith only [pos,mul_le_mul_of_nonneg_right (pair_room z.big).1 pos])
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have test := d.many_tests z stop ext fix al norm
    (fun V hv => scalar_motion b₀ x (rowBasis Ω D₀) V _ (m₁ V hv))
  have up := z.growing_sum d.field ext.field al g (extra_count tp ext.added) ord l su f (o C) test
  have first := m₂.relax (pa.trans (ta.trans (ti.trans cl)))
  obtain ⟨pad,fee,_⟩ := growing_probes z.big ord
  exact (z.sign_criterion (d.keep tp le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    (pow_pos tp _) (Nat.pow_le_pow_right tp (by decide)) fee pad ext.rank
    (fun V hv => (fix V hv).trans (ti.trans cl)) al l w (first.first l) first.tracks).not_ge up

end

/-! Removing one slot for the original alphabet, at all required orders using a single basis. -/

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

def ReductionAt (b₀ : OrthonormalBasis D₀ ℝ E)
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (t : ℕ) (μ δ : ℝ) : Prop :=
  ∀ {Ω F : Type} [Fintype Ω] [DecidableEq Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], Fintype.card Ω ≤ t^13343000 →
      ∀ c₀ : OrthonormalBasis (Ω → D₀) ℝ F,
        Removal b₀ c₀ s B (inserts b₀ c₀ J K) Q t μ δ

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.full_removal (d : Selected t k (t^75009700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (cap : Captures (relatives s B) id (t^74575000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ReductionAt b₀ s B J K Q t (clockAt t η k) δ := by
  intro Ω F _ _ _ _ _ ord c T ε en mo ep cost
  have st := inserts_stable b₀ c z.left z.right
  refine z.one_removal (stay z.ne _) ord st ?_ cap dp le_rfl
    (z.later (by omega : k ≤ t)).2.1 en mo ep cost
  intro Y n f l m
  have price := (rank_range (k:=k) z.big z.room.2.1.le d.step.le).1
  exact d.high_residual z stop ext fix al g ord c Y n f l
    (fun V hv => (m V (rel_sub d.sub.1 hv)).trans price)

theorem FieldData.full_removal (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (cap : Captures (relatives s B) id (t^74575000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ReductionAt b s B J K Q t (clockAt t η k) δ := by
  have : NeZero (finrank ℝ E) := ⟨(lt_of_le_of_lt (Nat.zero_le _) z.high).ne'⟩
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^75009700)
  obtain ⟨C,ext,fix,_⟩ := d.tight z le_rfl (by omega)
  obtain ⟨b,a,e,x,y⟩ := align_two ext.le
  exact ⟨b,d.full_removal z stop ext fix x y cap dp⟩

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthOrderInvariant -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathBudget.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

section
open Filter
open scoped BigOperators
open Sketch

set_option exponentiation.threshold 400000000
variable {t q n m r : ℕ} {ε : ℝ}

def orderLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 26967280)⁻¹+(5/6)^r)

theorem order_min (t q r : ℕ) : (tower t 26967280)⁻¹ ≤ orderLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem order_positive (t q r : ℕ) : 0 < orderLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (order_min _ _ _)

theorem order_recur (t q r : ℕ) :
    (5/6:ℝ)*orderLoss t q r ≤ orderLoss t q (r+1) := by
  rw [orderLoss,orderLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 26967280)]

theorem order_pay (t q r m : ℕ) :
    2*(tower t 26967280)⁻¹+(m:ℝ)*(6*orderLoss t q (r+1))+
      2/3*(slotCost m*orderLoss t q r) ≤ slotCost m*orderLoss t q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost; positivity
  have a := mul_le_mul_of_nonneg_left (order_recur t q r) u
  unfold slotCost at a ⊢
  linarith only [a,order_min t q (r+1),order_positive t q (r+1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (order_positive t q (r+1)).le]

theorem order_start (t q m : ℕ) : 2 ≤ slotCost m*orderLoss t q 0 := by
  have a : 1 ≤ orderLoss t q 0 := by
    rw [orderLoss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tower_one _ _))
      (le_add_of_nonneg_left (inv_nonneg.mpr (tower_pos _ _).le))
  have k : 2 ≤ slotCost m := by unfold slotCost; linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact k.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans k) a)

theorem order_spend (big : 6000001 ≤ t) (dn : (n:ℝ) ≤ tower t 4)
    (dm : (m:ℝ) ≤ tower t 4) (q r : ℕ) :
    n*(slotCost m*orderLoss t q r) ≤ orderLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have f : slotCost m ≤ (tower t 4)^2 := by
    unfold slotCost
    nlinarith only [dm,b,w]
  have k := (mul_le_mul dn f (show 0 ≤ slotCost m by unfold slotCost; positivity)
    (tower_pos _ _).le).trans ((pow_succ' _ 2).symm.le.trans
      (tower_raise big (by decide : 4 < 5) (by omega)))
  rw [← mul_assoc,show orderLoss t (q+1) r = tower t 5*orderLoss t q r by
    simp only [orderLoss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right k (order_positive _ _ _).le

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathEstimate.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Uniform control with a remaining allowance of repetitions shared by all lower tensor orders. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

def OrderMove (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (V : Rot E) (t : ℕ) (μ : ℝ) (q : ℕ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ q →
    ∀ (r : ℕ) (X : F), ‖X‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
    (tower t 5)^r*ε ≤ μ →
    (∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ ε) →
    ‖X - liftRot b c V X‖ ≤ orderLoss t q r

omit [FiniteDimensional ℝ E] in
theorem OrderMove.six (prev : OrderMove b s U V t μ q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (r : ℕ) (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (pay : (tower t 5)^r*ε ≤ μ)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ 2*ε) :
    ‖X - liftRot b c V X‖ ≤ 6*orderLoss t q r := by
  have y : ‖(1/6:ℝ) • X‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]; linarith
  have e := prev c ord r _ y ε ep pay fun W hW => by
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [fix W hW,ep]
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)] at e
  linarith only [e]

theorem order_zero (v : Admissible Q J K V) :
    OrderMove b s U V t μ 0 := by
  intro I F _ _ _ _ _ c ord r X _ _ _ _ _
  have z : (univ : Finset I) = ∅ := Finset.card_eq_zero.mp (by rw [card_univ]; omega)
  apply (telescope_slots b c Q v.fix X).trans
  rw [z,sum_empty]
  exact (order_positive _ _ _).le

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PairBranch.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! One projection creates lower-order pieces and a remainder of norm at most two thirds. Only the remainder needs more precision. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 400000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_parts (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26967280)⁻¹)
    (ord : Fintype.card I ≤ t^13343000)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ μ) :
    ∃ (X : Pieces I D J K) (W : E ⊗[ℝ] F),
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X-W)‖ ≤ (tower t 26967280)⁻¹ ∧
      ‖W‖ ≤ 2/3 ∧ InPlace b c s U W (tower t 5*ε/4) ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*ε := by
  have pos := (Nat.zero_le _).trans_lt a.high
  have small := (a.insertion_cost ord).1
  obtain ⟨H,W,⟨X,rfl⟩,bound,move,smallW,fixedW,error⟩ := step ord c norm fix p cost
  refine ⟨X,W,error,smallW,fixedW,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.BranchMotion.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Motion of the remainder is measured at the same distinguished slot. The number of slots is paid only when the order drops. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 400000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

variable {V : Rot E} {q : ℕ}

theorem order_branch (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26967280)⁻¹)
    (v : Admissible Q J K V) (ord : Fintype.card I ≤ q) (size : q ≤ t^13343000)
    (prev : OrderMove b s U V t μ q) (n : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε)
    (p : 0 ≤ ε) (r : ℕ)
    (cost : (tower t 5)^r*ε ≤ μ) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*orderLoss t q r := by
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b c V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (order_start _ _ _)))
  | succ r ih =>
    have ep := mul_nonneg (tower_pos t 5).le p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have le := le_mul_of_one_le_left ep (one_le_pow₀ (tower_one t 5) (n := r))
    obtain ⟨X,W,e,m,f,z⟩ := order_parts b c a step (ord.trans size) n fix p (le.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (tower t 5*ε) := by
      intro R hR
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have step := assembly_motion b c v.left v.right X
      (r := 6*orderLoss t q (r+1)) (fun j => prev.six b _ ((tail_card j.1).le.trans ord)
        _ _ (z j).1 p cost (z j).2)
    exact (branch_motion b c v.fix e step tail).trans (order_pay _ _ _ _)

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathMotion.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_step (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26967280)⁻¹)
    (v : Admissible Q J K V) (qmax : q+1 ≤ t^13343000)
    (prev : OrderMove b s U V t μ q) : OrderMove b s U V t μ (q+1) := by
  intro I F _ _ _ _ _ c ord r X n ε ep cost fix
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have l := a.big
  have big : 6000001 ≤ t := by omega
  have d := (dim_ceiling l a.dim).trans (tower_mono big (by decide : 3 ≤ 4))
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ tower t 4 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans ((a.insertion_cost size).2.trans d)
  have c₁ := (dim_ceiling l (size.trans (Nat.pow_le_pow_right a.room.1
    (by decide : (13343000:ℕ) ≤ 74767000)))).trans (tower_mono big (by decide : 3 ≤ 4))
  apply le_trans _ (order_spend big c₁ k q r)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  apply (order_branch b (tails j D) a step v under (by omega) prev
    (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
  refine mul_le_mul_of_nonneg_right ?_ (order_positive _ _ _).le
  rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))

theorem order_move (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26967280)⁻¹)
    (v : Admissible Q J K V) (qmax : q ≤ t^13343000) :
    OrderMove b s U V t μ q := by
  induction q with
  | zero => exact order_zero b v
  | succ _ ih => exact order_step b a step v qmax (ih (by omega))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_cycles (big : 6000001 ≤ t) :
    (tower t 5)^(4*t^26967280) ≤ tower t 26972280 := by
  have d : 4*t^26967280 ≤ t^26967281 := by
    rw [pow_succ' t 26967280]
    exact Nat.mul_le_mul_right _ (by omega)
  exact tensor_power big d (by decide)

theorem order_exact (big : 6000001 ≤ t) (dim : q ≤ t^13343000) :
    orderLoss t q (4*t^26967280) ≤ (tower t 26962280)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^26967280) ≤ (tower t 26967280)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 26962280) big dim (by decide)
  have w : 2 ≤ tower t 26962280 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [orderLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 26967280; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_invariant (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t (clockAt t η 6) (tower t 26967280)⁻¹)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ t^13343000)
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ clockAt t η 5)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 26962280)⁻¹ := by
  have l := a.big
  have big : 6000001 ≤ t := by omega
  have ep := (a.positive 5).le
  have cost : (tower t 5)^(4*t^26967280)*clockAt t η 5 ≤ clockAt t η 6 := by
    rw [show (6:ℕ)=5+1 by decide,clock_add,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (order_cycles big) ep
  exact (order_move b a step v ord c le_rfl _ X n _ ep cost fix).trans (order_exact big ord)

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRootLaw -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! The averaging law is supported on words within the length budget of the cover. -/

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

variable {a : ℝ}

theorem law_span (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) : j*n ≤ reachField δ a := by
  have p : 0 < a := by linarith only [big]
  apply Nat.le_floor
  rw [Nat.cast_mul,← one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ j*a*(δ*a^2)*a := by gcongr
    _ = j*(δ*a^4) := by ring
    _ ≤ 2 := bound
    _ ≤ 1*a := by linarith only [big]

theorem FieldData.short_comparison (z : FieldData t p s B J K η) (D : Finset (Rot E)) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ q ≤ reachField η (tower t 26972280) ∧
      law.Compares D η (clockAt t η 4) (clockAt t η 4) := by
  have l := z.big
  have big := tower_big (by omega : 6000001 ≤ t) 26972280 (by decide)
  have dp := z.room.2.1
  have ep := z.positive 4
  have sm := (z.later (by omega : 4 ≤ t)).2.2.2
  have tiny : η ≤ 1 := by simpa [clockAt] using (z.later (by omega : 0 ≤ t)).2.2.2
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp (orient_box z.big z.low tiny) lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  exact ⟨law,_,w,law_span big dp (orient_count z.big z.dim) hi,fix⟩

end

/-! Dimension dependence of the approximation to tensor averages. -/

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

theorem law_columns (big : 120000000 ≤ t) (dim : n ≤ t^74767000) (ord : q ≤ t^13343000)
    (ep : 0 ≤ η) : (n:ℝ)^q*(q*η) ≤ clockAt t η 4 := by
  have hi : 6000001 ≤ t := by omega
  have p := tower_pos t 26972280
  have q₀ := (dim_ceiling big (ord.trans (Nat.pow_le_pow_right (by omega)
    (by decide : (13343000:ℕ) ≤ 74767000)))).trans (tower_mono hi (by decide : 3 ≤ 26972280))
  have n₀ := (pow_le_pow_left₀ (Nat.cast_nonneg _) (dim_ceiling big dim) q).trans
    (tensor_power (c:=26972280) hi ord (by decide))
  rw [clockAt,mul_comm (q:ℝ),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul n₀ q₀ (by positivity) p.le).trans ?_) ep
  rw [← sq]
  exact pow_le_pow_right₀ (tower_one _ _) (by decide)

theorem FieldData.column_error (z : FieldData t p s B J K η)
    (e : δ ≤ clockAt t η 4) :
    2*clockAt t η 4+(1+clockAt t η 4)*δ+2*clockAt t η 4 ≤ clockAt t η 5 := by
  have b := z.big
  have l := (z.later (by omega : 4 ≤ t)).2.2.2
  have p := (z.positive 4).le
  have g := tower_big (by omega : 6000001 ≤ t) 26972280 (by decide)
  rw [show (5:ℕ)=4+1 by decide,clock_add,pow_one]
  linarith only [p, mul_le_mul_of_nonneg_left g p, mul_le_mul_of_nonneg_left e
    (show 0 ≤ 1+clockAt t η 4 by positivity),mul_le_of_le_one_right p l]

end

/-! Uniform product tests for each field rotation that fixes the captured space pointwise. -/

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

variable {law : Law E} {Q : Submodule ℝ E}

def LeftMoments (law : Law E) (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ V, Admissible Q J K V → ∀ {Ω : Type} [Fintype Ω], Fintype.card Ω ≤ k →
    ∀ z w : Ω → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ δ

theorem FieldData.test_moments (a : FieldData t p s B J K η)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (step : ReductionAt b s B J K Q t (clockAt t η 6) (tower t 26967280)⁻¹)
    (test : law.Compares (relatives s B) η (clockAt t η 4) (clockAt t η 4)) :
    LeftMoments law Q J K (t^13343000) (tower t 26962280)⁻¹ := by
  classical
  intro V v Ω _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (Ω → D)
  let c : OrthonormalBasis (Ω → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply order_invariant b a step c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  refine (productAt_fixed b c n hW (a.positive 4).le a.room.2.1.le test).trans
    (a.column_error ?_)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact law_columns a.big a.dim ord a.room.2.1.le

theorem law_accuracy (big : 120000000 ≤ t) :
    (tower t 26972280)⁻¹+(tower t 26972280)⁻¹ ≤ (tower t 26967280)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have g : 2 ≤ tower t 26967280 := le_trans (by norm_num) (tower_big b _ (by decide))
  rw [← two_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right g (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise b (by decide) (by omega)))

end

/-! The large separated set and the averaging law share one field and one exceptional space. -/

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

structure FieldDesign (t p : ℕ) (D T : Finset (Rot E)) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (law : Law E) (η : ℝ) : Prop where
  rank : finrank ℝ Q ≤ t^74575000
  field : forbidden J K Q = Q
  fix : Fixed D id Q.starProjection (clockAt t η 36)
  words : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  short : ∃ q, law.Short D q ∧ q ≤ reachField η (tower t 26972280)
  test : LeftMoments law Q J K (t^13343000) (tower t 26962280)⁻¹

variable [Finite I]

theorem FieldData.design (z : FieldData t p s B J K η) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η := by
  have h := z.big
  obtain ⟨Q,T,rk,f,fix,cap,w,a,m,q,_⟩ := z.words s (stay z.ne _) 6 (by omega)
  obtain ⟨law,n,sh,fee,test⟩ := z.short_comparison (relatives s B)
  have acc : Captures (relatives s B) id (t^74575000) (clockAt t η 6) (tower t 26967280)⁻¹ Q :=
    fun P r g x u e => (cap P r g x u e).trans (law_accuracy z.big)
  obtain ⟨b,step⟩ := z.full_removal (by omega : 6+37 ≤ t) acc (inv_nonneg.mpr (tower_pos _ _).le)
  exact ⟨T,Q,law,rk,f,fix,w,a,m,q,⟨n,sh,fee⟩,z.test_moments b step test⟩

end

/-! Rescale the fourth moment argument at a base lying between two nearby powers. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

structure RootWindow (t u : ℕ) : Prop where
  big : 6000001 ≤ u
  low : t^5196 ≤ u^100
  high : u^100 ≤ t^5197

theorem root_window (big : 120000000 ≤ t) :
    ∃ u, RootWindow t u := by
  have tp : 0 < t := by omega
  obtain ⟨u,a,b,c⟩ := Fractional.round (by decide) (by omega : 2*100+1 ≤ t)
    (Nat.pow_le_pow_right tp (by decide : 100 ≤ 5196))
  refine ⟨u,by omega,b,?_⟩
  rw [show 5197=5196+1 by decide,pow_succ' t 5196]
  exact c.trans (Nat.mul_le_mul_right _ (by omega))

end

/-! The existing moment law at the new base is a consequence of the tested range. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem RootWindow.upper (a : RootWindow t u) (tp : 0 < t)
    (fit : 5197*k ≤ 100*m) : u^k ≤ t^m := by
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul]
  exact (Nat.pow_le_pow_left a.high k).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp fit)

theorem RootWindow.lower (a : RootWindow t u)
    (fit : 100*m ≤ 5196*k) : t^m ≤ u^k := by
  have h := a.big
  have tp := Nat.pos_of_ne_zero (show t ≠ 0 by
    intro z
    have o := a.high
    rw [z,zero_pow (by decide)] at o
    exact (by positivity : 0 < u^100).not_ge o)
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul u]
  exact (Nat.pow_le_pow_right tp fit).trans (by
    rw [pow_mul t]
    exact Nat.pow_le_pow_left a.low _)

theorem RootWindow.order (a : RootWindow t u) (tp : 0 < t) (dp : 0 < d) (dim : d ≤ t^74767000) :
    Pace.Sketch.momentOrder u d ≤ t^13343000 := by
  have p := a.big
  have b : d < u^1438935 := by
    apply lt_of_le_of_lt (dim.trans (a.lower (by decide : 100*74767000 ≤ 5196*(1438934:ℕ))))
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  have h : Nat.log u d < 1438935 :=
    (Nat.log_lt_iff_lt_pow (by omega) dp.ne').mpr b
  unfold Pace.Sketch.momentOrder Pace.Sketch.powerLength
  apply a.upper tp
  omega

end

/-! Matching the measured moment range to the hypotheses of the small rotation argument. -/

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

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem RootWindow.precision (a : RootWindow t u) (tp : 0 < t) :
    tower t 26943447 ≤ tower u 518560 ∧ tower u 518560 ≤ tower t 26962280 := by
  unfold tower
  exact ⟨pow_le_pow_right₀ (by norm_num) (a.lower (by decide)),
    pow_le_pow_right₀ (by norm_num) (a.upper tp (by decide))⟩

theorem FieldDesign.moments (m : FieldDesign t p D T J K Q law η)
    (a : RootWindow t u) (tp : 0 < t) (dp : 0 < finrank ℝ E) (dim : finrank ℝ E ≤ t^74767000) :
    Pace.Sketch.MomentLaw law u Q J K := by
  intro V v Ω _ ord x y h g
  exact (m.test V ⟨v.left,v.right,v.fix⟩ (ord.trans (a.order tp dp dim)) x y h g).trans
    (inv_anti₀ (tower_pos _ _) (a.precision tp).2)

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end
