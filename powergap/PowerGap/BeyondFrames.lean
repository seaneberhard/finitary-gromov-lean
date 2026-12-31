/- Growth project. Left action on the entire frame.
   Apache-2.0. -/
module
public import PowerGap.Rows
public import PowerGap.BeyondSteering
public import PowerGap.BeyondAverages
public import PowerGap.ScalarAverage
public import PowerGap.FrontShieldField

@[expose] public noncomputable section
namespace Growth.FrameRows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
omit [FiniteDimensional ℝ E] in
theorem tensor (O : Rot E) (x y : E) :
    O.rTensor E (x ⊗ₜ[ℝ] y) = O x ⊗ₜ[ℝ] y := rfl

def left (U : Γ →* Rot E) : Γ →* Rot (E ⊗[ℝ] E) where
  toFun g := (U g).rTensor E
  map_one' := by
    rw [map_one]
    apply LinearIsometryEquiv.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,a,b]

  map_mul' g h := by
    rw [map_mul]
    apply LinearIsometryEquiv.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,a,b]


omit [FiniteDimensional ℝ E] in
theorem left_tensor (U : Γ →* Rot E) (g : Γ) (x y : E) :
    left U g (x ⊗ₜ[ℝ] y) = U g x ⊗ₜ[ℝ] y := rfl

theorem left_vec (U : Γ →* Rot E) (g : Γ) (A : E →L[ℝ] E) :
    left U g (vec A) = vec (op (U g)*A) := by
  simp only [vec,map_sum,left_tensor]
  rfl

theorem left_mat (U : Γ →* Rot E) (g : Γ) (v : E ⊗[ℝ] E) :
    mat (left U g v) = op (U g)*mat v := by
  nth_rw 1 [←vec_mat v]
  rw [left_vec,mat_vec]

theorem size : finrank ℝ (E ⊗[ℝ] E) = (finrank ℝ E)^2 := by
  rw [Module.finrank_tensorProduct,pow_two]

theorem same (U : Γ →* Rot E) (g h : Γ) :
    ‖op (left U g)-op (left U h)‖ ≤ ‖op (U g)-op (U h)‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [sub_apply]
  change ‖left U g v-left U h v‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  let e := stdOrthonormalBasis ℝ E
  rw [pair_norm e,map_sub,left_mat,left_mat,←sub_mul,mul_pow,pair_norm e,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_apply_eq_comp,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm ..) 2
end Growth.FrameRows
end
@[expose] public noncomputable section
namespace Growth.FrameRows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
set_option backward.isDefEq.respectTransparency false

def col (P : Submodule ℝ (E ⊗[ℝ] E)) (a : E) : E →L[ℝ] P :=
  P.orthogonalProjectionOnto.comp
    (LinearMap.toContinuousLinearMap ((TensorProduct.mk ℝ E E).flip a))

theorem col_apply (P : Submodule ℝ (E ⊗[ℝ] E)) (a x : E) :
    (col P a x : E ⊗[ℝ] E) = P.starProjection (x ⊗ₜ[ℝ] a) := rfl

def cols (P : Submodule ℝ (E ⊗[ℝ] E)) : E →ₗ[ℝ] E →L[ℝ] P where
  toFun := col P
  map_add' := by
    intro a b
    ext x
    rw [add_apply,Submodule.coe_add,col_apply,col_apply,col_apply,tmul_add,map_add]
  map_smul' := by
    intro s a
    ext x
    rw [RingHom.id_apply,smul_apply,Submodule.coe_smul_of_tower,col_apply,col_apply,
      tmul_smul,map_smul]

theorem cols_apply (P : Submodule ℝ (E ⊗[ℝ] E)) (a x : E) :
    (cols P a x : E ⊗[ℝ] E) = P.starProjection (x ⊗ₜ[ℝ] a) := rfl

theorem size_col (P : Submodule ℝ (E ⊗[ℝ] E)) (a : E) : ‖cols P a‖ ≤ ‖a‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (P.norm_starProjection_apply_le (x ⊗ₜ[ℝ] a)).trans_eq (by rw [norm_tmul,mul_comm])

theorem gram (P : Submodule ℝ (E ⊗[ℝ] E)) (a b x y : E) :
    ⟪((adjoint (E:=E) (F:=↥P) (𝕜:=ℝ) (cols P b)).comp (cols P a)) x,y⟫ =
      ⟪P.starProjection (x ⊗ₜ[ℝ] a),y ⊗ₜ[ℝ] b⟫ := by
  rw [comp_apply,adjoint_inner_left]
  change ⟪P.starProjection (x ⊗ₜ[ℝ] a),P.starProjection (y ⊗ₜ[ℝ] b)⟫ = _
  rw [←inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (starProjection_apply_mem ..)]
end Growth.FrameRows
end
@[expose] public noncomputable section
namespace Growth.FrameRows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
omit [FiniteDimensional ℝ E] in
theorem norm_from (e : 0 ≤ s) (h : ∀ y, |⟪x,y⟫| ≤ s*‖y‖) : ‖x‖ ≤ s := by
  rcases (norm_nonneg x).eq_or_lt with u|u
  · rwa [←u]
  have a := h x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at a
  exact (mul_le_mul_iff_left₀ u).mp a

theorem error (p : commError P.starProjection (left U g) ≤ δ)
    (l : ‖a‖ ≤ 1) (r : ‖b‖ ≤ 1) :
    commError ((adjoint (E:=E) (F:=↥P) (𝕜:=ℝ) (cols P b)).comp (cols P a)) (U g) ≤ δ := by
  have e := (norm_nonneg _).trans p
  let T := (adjoint (E:=E) (F:=↥P) (𝕜:=ℝ) (cols P b)).comp (cols P a)
  let D := P.starProjection*op (left U g)-op (left U g)*P.starProjection
  apply opNorm_le_bound _ e
  intro x
  change ‖T (U g x)-U g (T x)‖ ≤ _
  apply norm_from (by positivity)
  intro y
  obtain ⟨w,rfl⟩ := (U g).surjective y
  have j : ⟪T (U g x)-U g (T x),U g w⟫ = ⟪D (x ⊗ₜ[ℝ] a),left U g (w ⊗ₜ[ℝ] b)⟫ := by
    change _ = ⟪P.starProjection (left U g (x ⊗ₜ[ℝ] a)) -
      left U g (P.starProjection (x ⊗ₜ[ℝ] a)),left U g (w ⊗ₜ[ℝ] b)⟫
    unfold T
    rw [inner_sub_left,inner_sub_left,LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map,gram,gram,left_tensor,left_tensor]
  rw [j,LinearIsometryEquiv.norm_map]
  apply (abs_real_inner_le_norm (D (x ⊗ₜ[ℝ] a)) (left U g (w ⊗ₜ[ℝ] b))).trans
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply (D.le_opNorm _).trans
    apply mul_le_mul p _ (norm_nonneg _) e
    rw [norm_tmul]
    exact mul_le_of_le_one_right (norm_nonneg _) l
  rw [LinearIsometryEquiv.norm_map,norm_tmul]
  exact mul_le_of_le_one_right (norm_nonneg _) r

theorem evaluation (p : ‖Pᗮ.starProjection z‖ ≤ ε)
    (q : ‖cols P a x‖ ≤ s) (l : ‖a‖ ≤ 1) (u : ‖x‖ ≤ 1) :
    |⟪mat z a,x⟫| ≤ ‖z‖*s+ε := by
  rw [mat_inner,←starProjection_add_starProjection_orthogonal (K:=P) z,inner_add_left]
  rw [starProjection_add_starProjection_orthogonal]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [inner_starProjection_left_eq_right]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left q (norm_nonneg _))
  apply (abs_real_inner_le_norm ..).trans
  rw [norm_tmul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) l).trans u)).trans p
end Growth.FrameRows
end
@[expose] public noncomputable section
namespace Growth.FrameRows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
def jump (U : Γ →* Rot E) (A : E →L[ℝ] E) (ρ : ℝ) (g : Γ) :=
  ρ⁻¹ • vec ((op (U g)-1)*A)

theorem jump_law (U : Γ →* Rot E) (A : E →L[ℝ] E) (ρ : ℝ) :
    MovingCenter.Cocycle (left U) (jump U A ρ) := by
  intro x y
  rw [jump,jump,jump,map_smul,left_vec,←smul_add,←vec_add,map_mul,map_mul]
  congr 2
  noncomm_ring

theorem jump_at (U : Γ →* Rot E) (A : E →L[ℝ] E) (p : 0 < ρ) (z : E ⊗[ℝ] E) :
    MovingCenter.atPoint (left U) (jump U A ρ) z = jump U (A+ρ • mat z) ρ := by
  funext x
  rw [MovingCenter.atPoint,jump,jump,mul_add,mul_smul_comm,vec_add,vec_smul,smul_add,
    inv_smul_smul₀ p.ne',sub_mul _ _ (mat z),one_mul,vec_sub,←left_vec,vec_mat,add_sub_assoc]

theorem jump_mat (U : Γ →* Rot E) (A : E →L[ℝ] E) (p : 0 < ρ) (g : Γ) :
    ρ • mat (jump U A ρ g) = (op (U g)-1)*A := by
  rw [jump,map_smul,mat_vec,smul_inv_smul₀ p.ne']

theorem jump_bound (u : ‖(op (U g)-1)*A‖ ≤ ρ) (p : 0 < ρ)
    (k : 0 ≤ K) (d : (finrank ℝ E:ℝ) ≤ K^2) :
    ‖jump U A ρ g‖ ≤ K := by
  rw [jump,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_comm (ρ^2)]
  exact (vec_bound _).trans (mul_le_mul d (pow_le_pow_left₀ (norm_nonneg _) u 2)
    (sq_nonneg _) (sq_nonneg _))

theorem jump_dist (p : 0 < ρ) (k : 0 ≤ K) (d : (finrank ℝ E:ℝ) ≤ K^2)
    (u : ‖op (U g)-op (U g')‖ ≤ δ) (v : ‖A‖ ≤ s) :
    ‖jump U A ρ g - jump U A ρ g'‖ ≤ ρ⁻¹*(K*(δ*s)) := by
  rw [jump,jump,←smul_sub,←vec_sub,←sub_mul,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := (norm_nonneg _).trans u
  have b := (norm_nonneg _).trans v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (vec_bound _).trans (mul_le_mul d (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le ..).trans
    (mul_le_mul u v (norm_nonneg _) a)) 2) (sq_nonneg _) (sq_nonneg _))
end Growth.FrameRows
end


/- Growth project. Counting the moving part of a corrected frame.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FramePrice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
def long (W₀ : ℝ) := count (W₀^100) 23000
def precise (W₀ ρ : ℝ) := ρ*(W₀^10010000)⁻¹

structure Bank (R : Finset Γ) (U : Γ →* Rot E) {Λ : Type} (π : Γ → Λ)
    (D₀ : Finset Λ) (K W₀ ρ : ℝ) : Prop where
  alpha : Alphabet R
  large : 30000 ≤ W₀
  small : K^3 ≤ W₀
  one : 1 ≤ K
  pos : 0 < ρ
  limit : ρ*W₀^3002000 ≤ 1
  rank : 2*((finrank ℝ E:ℝ)^4+(finrank ℝ E:ℝ)^2+1) ≤ K
  labels : ∀ g ∈ R^(long W₀), π g ∈ D₀
  agree : ∀ g ∈ R^(long W₀), ∀ h ∈ R^(long W₀), π g = π h →
    ‖op (U g)-op (U h)‖ ≤ precise W₀ ρ

structure Corrected (R : Finset Γ) (U : Γ →* Rot E) (C : E →L[ℝ] E)
    (P : Submodule ℝ (E ⊗[ℝ] E)) (W₀ ρ : ℝ) : Prop where
  bound : ∀ y ∈ R, ‖jump U C ρ y‖ ≤ W₀
  move : ∀ y ∈ R, ‖Pᗮ.starProjection (jump U C ρ y)‖ ≤ (W₀^4400)⁻¹
  comm : ∀ y ∈ R, commError P.starProjection (left U y) ≤ (W₀^44000)⁻¹

omit [FiniteDimensional ℝ E] in
theorem Bank.base (h : Bank R U π D₀ K W₀ ρ) :
    1 ≤ W₀ ∧ K ≤ W₀ ∧ ρ ≤ 1 ∧ (finrank ℝ E:ℝ) ≤ K^2 := by
  have t := (by norm_num : (1:ℝ) ≤ 30000).trans h.large
  have p := h.pos
  have r := h.rank
  have s : K ≤ W₀ := (le_self_pow₀ h.one (by decide : 3 ≠ 0)).trans h.small
  refine ⟨t,s,?_,?_⟩
  · exact (le_mul_of_one_le_right p.le (one_le_pow₀ t)).trans h.limit
  apply le_trans _ (le_self_pow₀ h.one (by decide : 2 ≠ 0))
  nlinarith only [r,sq_nonneg ((finrank ℝ E:ℝ)-1),sq_nonneg (finrank ℝ E:ℝ),
    show 0 ≤ (finrank ℝ E:ℝ)^4 by positivity]

theorem Bank.rankHS (h : Bank R U π D₀ K W₀ ρ) :
    2*((finrank ℝ (E ⊗[ℝ] E):ℝ)^2+finrank ℝ (E ⊗[ℝ] E)+1) ≤ K := by
  rw [FrameRows.size,Nat.cast_pow,←pow_mul]
  exact h.rank
end Growth.FramePrice
end
@[expose] public noncomputable section
namespace Growth.FramePrice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
theorem Bank.matches (h : Bank R U π D₀ K W₀ ρ) (v : ‖C‖ ≤ 3)
    (p : g ∈ R^(long W₀)) (q : g' ∈ R^(long W₀)) (a : π g = π g') :
    ‖op (left U g)-op (left U g')‖ ≤ close (W₀^100) ∧
      ‖jump U C ρ g-jump U C ρ g'‖ ≤ close (W₀^100) := by
  obtain ⟨o,s,t,d⟩ := h.base
  have f := zero_lt_one.trans_le o
  have z := zero_lt_one.trans_le h.one
  have u := h.agree g p g' q a
  have e : W₀^2*(W₀^10010000)⁻¹ ≤ close (W₀^100) := by
    rw [close,←pow_mul,mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ o (by decide)
  constructor
  · refine (same U g g').trans (u.trans (le_trans ?_ e))
    exact mul_le_mul_of_nonneg_right (t.trans (one_le_pow₀ o)) (by positivity)
  refine (jump_dist h.pos z.le d u v).trans (le_trans ?_ e)
  unfold precise
  rw [inv_mul_le_iff₀ h.pos]
  have r : K*3 ≤ W₀^2 := by
    rw [pow_two]
    exact mul_le_mul s ((by norm_num : (3:ℝ) ≤ 30000).trans h.large) (by norm_num) f.le
  calc
    _ = ρ*((K*3)*(W₀^10010000)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      r
      (by positivity)) h.pos.le

theorem exact_lift (T : E →L[ℝ] E) :
    liftOp (LinearIsometry.id : E →ₗᵢ[ℝ] E) T = T := by
  ext x
  exact lift_on (LinearIsometry.id : E →ₗᵢ[ℝ] E) T x
end Growth.FramePrice
end
@[expose] public noncomputable section
namespace Growth.FramePrice
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O M : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
theorem correct (h : Bank R U π D₀ K W₀ ρ)
    (j : ‖A‖ ≤ 2) (l : ∀ y ∈ R, ‖(op (U y)-1)*A‖ ≤ ρ) :
    ∃ C : E →L[ℝ] E, ‖C-A‖ ≤ ρ*W₀^3002000 ∧
      ∃ P : Submodule ℝ (E ⊗[ℝ] E), Corrected R U C P W₀ ρ ∧
        (1000*log (W₀^100))*finrank ℝ P ≤ log D₀.card := by
  obtain ⟨u,s,_,d⟩ := h.base
  have o := zero_lt_one.trans_le u
  have k := zero_lt_one.trans_le h.one
  have w := le_self_pow₀ u (by decide : 100 ≠ 0)
  obtain ⟨I,i,e,f,z,a,b⟩ := MovingCenter.choose h.alpha (jump_law U A ρ)
    (s.trans w) (h.large.trans w) h.one h.rankHS
    (fun g m => jump_bound (l g m) h.pos k.le d)
  rw [jump_at U A h.pos] at b
  let C := A+ρ • mat z
  have r : ‖C-A‖ ≤ ρ*W₀^3002000 := by
    rw [show C-A = ρ • mat z by unfold C;abel,norm_smul,Real.norm_of_nonneg h.pos.le]
    rw [←pow_mul] at a
    refine mul_le_mul_of_nonneg_left ((mat.le_opNorm z).trans ?_) h.pos.le
    exact (mul_le_of_le_one_left (norm_nonneg _) mat_bound).trans a
  have t : ‖C‖ ≤ 3 := by
    have rr := norm_sub_norm_le C A
    linarith only [rr,r,h.limit,j]
  let J : (E ⊗[ℝ] E) →ₗᵢ[ℝ] (E ⊗[ℝ] E) := LinearIsometry.id
  have m : Input R (left U) (jump U C ρ) J (left U) (W₀^100) K := by
    refine ⟨h.alpha,?_,h.large.trans w,h.one,?_,s.trans w,b.bound,b.law⟩
    · intro g _ v
      change ‖left U g v-left U g v‖ ≤ _
      rw [sub_self,norm_zero]
      unfold close
      positivity
    apply le_trans _ (s.trans w)
    nlinarith only [h.rankHS, sq_nonneg (finrank ℝ (E ⊗[ℝ] E):ℝ),
      Nat.cast_nonneg (α:=ℝ) (finrank ℝ (E ⊗[ℝ] E))]
  obtain ⟨P,v⟩ := m.active b
  refine ⟨C,r,P,⟨fun y hy => (b.bound y hy).trans h.small,?_,?_⟩,
    SteeringCode.cost m v h.labels (fun _ u _ w a => h.matches t u w a)⟩
  · intro y hy
    have a := v.move y hy
    unfold J at a
    rw [exact_lift,←pow_mul] at a
    exact a
  intro y hy
  have a := v.comm y hy
  unfold J at a
  rw [exact_lift,←pow_mul] at a
  exact a
end Growth.FramePrice
end

/- Growth project. Local field and capture costs.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LeafPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
structure Plan where
  B : ℕ
  r : ℕ
  δ : ℝ
  big : 10^15 ≤ B
  pos : 0 < r
  high : 0 < δ
  tiny : (B:ℝ)^100000 * δ ≤ 1/10^12

theorem Plan.bp (c : Plan) : 0 < c.B := (by decide : 0 < 10^15).trans_le c.big

def tolAt (c : Plan) (a : ℕ) := (c.B:ℝ)^a*c.δ
def err (c : Plan) (a : ℕ) := ((c.B:ℝ)^a)⁻¹

theorem base (c : Plan) : (10:ℝ)^15 ≤ c.B := by exact_mod_cast c.big
theorem bp (c : Plan) : 0 < (c.B:ℝ) := Nat.cast_pos.mpr c.bp
theorem unit (c : Plan) : 1 ≤ (c.B:ℝ) := by linarith only [base c]
theorem ep (c : Plan) (a) : 0 < tolAt c a :=
  mul_pos (pow_pos (bp _) _) c.high
theorem rp (c : Plan) (a) : 0 < err c a := inv_pos.mpr (pow_pos (bp _) _)
theorem limit (c : Plan) (a) : err c a ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (unit _))

theorem monotone (c : Plan) (p : a ≤ b) : tolAt c a ≤ tolAt c b :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (unit _) p) c.high.le
theorem anti (c : Plan) (p : a ≤ b) : err c b ≤ err c a :=
  inv_anti₀ (pow_pos (bp _) _) (pow_le_pow_right₀ (unit _) p)

theorem advance (c : Plan) (a b) :
    (c.B:ℝ)^b * tolAt c a = tolAt c (a+b) := by
  rw [tolAt,tolAt,←mul_assoc,mul_comm ((c.B:ℝ)^b),pow_add]
theorem next (c : Plan) (a) : (c.B:ℝ)*tolAt c a = tolAt c (a+1) := by
  simpa only [pow_one] using advance c a 1
theorem step (c : Plan) (p : x ≤ 10^15) (q : a+1 ≤ b) :
    x*tolAt c a ≤ tolAt c b := by
  refine (mul_le_mul_of_nonneg_right (p.trans (base c)) (ep c a).le).trans ?_
  rw [next]
  exact monotone _ q

theorem plus (c : Plan) (p : a ≤ b) :
    tolAt c a+2*tolAt c b ≤ tolAt c (b+1) := by
  linarith only [monotone c p, step c (by norm_num : (3:ℝ) ≤ 10^15) (le_refl (b+1))]

theorem plus' (c : Plan) (p : a ≤ b) :
    tolAt c b+2*tolAt c a ≤ tolAt c (b+1) := by
  linarith only [monotone c p,step c (by norm_num : (3:ℝ) ≤ 10^15) (le_refl (b+1))]

theorem tiny (c : Plan) (p : a ≤ 100000) : tolAt c a ≤ 1/10^12 :=
  (monotone c p).trans c.tiny
end Growth.LeafPrices
end
@[expose] public noncomputable section
namespace Growth.LeafPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem errors (c : Plan) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)*err c 50 ≤ err c 20 ∧ Real.sqrt ((d:ℝ)*err c 50) ≤ err c 20 := by
  have h : (d:ℝ)*err c 50 ≤ err c 40 := by
    rw [err,err,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (pow_pos (bp _) _) (pow_pos (bp _) _),one_mul]
    exact (mul_le_mul_of_nonneg_right p (by positivity)).trans (by
      rw [←pow_succ'];exact pow_le_pow_right₀ (unit _) (by decide))
  refine ⟨h.trans (anti _ (by decide)),(Real.sqrt_le_iff).mpr ⟨(rp ..).le,?_⟩⟩
  rw [err,err,inv_pow,←pow_mul,show 20*2=40 by decide]
  exact h

theorem paid (c : Plan) (a : ℕ) (p : (d:ℝ) ≤ c.B) :
    cutError d (err c 50) (tolAt c a) ≤ tolAt c (a+160) ∧
    correctionCost d (err c 50) (tolAt c a) ≤ tolAt c (a+160) := by
  have b := bp c
  have g := ep c a
  have q := pow_le_pow_left₀ (Nat.cast_nonneg _) p 2
  have y (x : ℕ) (w : x ≤ 150) :
      (d:ℝ)^2*((c.B:ℝ)^x*(2*tolAt c a)) ≤ 2*tolAt c (a+152) := by
    calc
      _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^150*(2*tolAt c a)) := by
        gcongr
        exact unit c
      _ = 2*tolAt c (a+152) := by rw [←advance];ring
  have z : tolAt c a*(c.B:ℝ)^50 ≤ tolAt c (a+152) := by
    rw [mul_comm,advance];exact monotone _ (by omega)
  have h := step c (by norm_num : (5:ℝ) ≤ 10^15)
    (by omega : a+152+1 ≤ a+160)
  have f := ep c (a+152)
  unfold correctionCost cutError polarError err
  rw [inv_inv,inv_pow,inv_inv,←pow_mul,show 50*3=150 by decide]
  constructor <;> linarith only [h,y 50 (by decide),y 150 le_rfl,z,f]
end Growth.LeafPrices
end
@[expose] public noncomputable section
namespace Growth.LeafPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem charge (c : Plan) (p : (d:ℝ) ≤ c.B) :
    ((c.B^4:ℕ):ℝ)*((d:ℝ)*err c 10) ≤ (err c 1)^2/4 ∧
    (d:ℝ) < ((c.B^4:ℕ):ℝ)*((err c 1)^2/4) ∧
    0+(d:ℝ)*err c 3 ≤ (err c 1)^2 := by
  rw [Nat.cast_pow,err,err,err,pow_one]
  have u := bp c
  have m : (4:ℝ) < c.B := by linarith only [base c]
  constructor
  · field_simp
    have v := pow_le_pow_right₀ (unit c) (show 2 ≤ 4 by decide)
    nlinarith only [v,m,p,u]
  constructor
  · field_simp
    nlinarith
  rw [zero_add]
  field_simp
  exact p

theorem fees (c : Plan) (a : ℕ) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)^2*((err c 10)⁻¹*(((c.B^4:ℕ):ℝ)*tolAt c a)) ≤ tolAt c (a+16) ∧
    (d:ℝ)^2*((err c 3)⁻¹*(4*tolAt c (a+16))) ≤ tolAt c (a+22) := by
  have y := bp c
  have z := ep c a
  have t := ep c (a+16)
  rw [err,err,inv_inv,inv_inv,Nat.cast_pow]
  constructor
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) p 2) (by positivity)).trans_eq ?_
    rw [←advance]
    ring
  have u : (4:ℝ) ≤ c.B := by linarith only [base c]
  calc
    _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^3*((c.B:ℝ)*tolAt c (a+16))) := by gcongr
    _ = tolAt c (a+22) := by rw [←advance,←advance];ring
end Growth.LeafPrices
end
@[expose] public noncomputable section
namespace Growth.LeafPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
structure Caught (c : Plan) (a : ℕ) (B : Finset (Rot F))
    (J K : F →L[ℝ] F) (P : Submodule ℝ F) : Prop where
  rank : finrank ℝ P ≤ c.r
  field : forbidden J K P = P
  covers : Captures B id (c.r) (tolAt c a) (2*err c 1) P
  fixed : Fixed B id P.starProjection (tolAt c (a+22))

theorem choose (s : ScalarList J K) (t : ∀ x ∈ B, MatchingAlphabet.Linear J K x)
    (p : (finrank ℝ F:ℝ) ≤ c.B) (q : 100*c.r ≤ finrank ℝ F)
    (hard : Rotations.Rigid B op (c.r) (tolAt c (a+22))) :
    ∃ P, Caught c a B J K P := by
  have v := fees c a p
  have u := charge c p
  have b : CaptureBudget B id (c.r) (c.B^4) (tolAt c (a+22))
      (tolAt c a) (err c 10) (err c 1) :=
    ⟨hard,by omega,(ep ..).le,rp ..,v.1.trans (monotone c (by omega)),(rp ..).le,u.1,u.2.1⟩
  obtain ⟨P,r,e,f⟩ := b.stable
  obtain ⟨Q,g,x,y,z⟩ := StableRefine s (fun _ h => (t _ h).1.eq) (fun _ h => (t _ h).2.eq)
    hard (by omega) r (fun _ h => (f _ h).trans v.1) (rp c 3) v.2
  refine ⟨Q,g,x,?_,fun _ h => (y _ h).trans v.2⟩
  rw [two_mul]
  exact e.pull (rp ..).le z u.2.2
end Growth.LeafPrices
end
@[expose] public noncomputable section
namespace Growth.LeafPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem cut (c : Plan) (p : (d:ℝ) ≤ c.B) :
    (4*err c 20)^2 + (d:ℝ)*err c 3 ≤ (2*err c 1)^2 ∧ 4*err c 20 ≤ err c 1 := by
  have m := (charge c p).2.2
  have s : 4*err c 20 ≤ err c 1 := by
    have q : (4:ℝ) ≤ c.B := by linarith only [base c]
    refine (mul_le_mul q (anti c (by decide : 2 ≤ 20)) (rp ..).le (bp c).le).trans ?_
    have b := bp c
    rw [err,err]
    field_simp
    exact le_rfl
  exact ⟨by nlinarith only [m,pow_le_pow_left₀ (by have := rp c 20;positivity) s 2,sq_nonneg (err c 1)],s⟩

theorem fee (c : Plan) (a : ℕ) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)^2*((err c 3)⁻¹*(14*tolAt c a)) ≤ tolAt c (a+6) := by
  have b := bp c
  have q : (14:ℝ) ≤ c.B := by linarith only [base c]
  have g := ep c a
  rw [err,inv_inv]
  calc
    _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^3*((c.B:ℝ)*tolAt c a)) := by gcongr
    _ = tolAt c (a+6) := by rw [←advance];ring

theorem away (g : Caught c b B J K P)
    (p : (finrank ℝ F:ℝ) ≤ c.B) (q : 100*c.r ≤ finrank ℝ F)
    (hard : Rotations.Rigid B op (c.r) (tolAt c l))
    (y : RankError T (8*c.r) (4*err c 20)) (v : ‖T‖ ≤ 7)
    (t : Fixed B id T (tolAt c a)) (f : a+6 ≤ b) (e : b ≤ l) :
    ‖Pᗮ.starProjection*T‖ ≤ 16*err c 1 := by
  have u := rp c 1
  obtain ⟨C,_,r,z,w⟩ := Front.gram_projection y v (P:=⊥) (by simp) t
    (rp c 3) (by positivity) (cut c p).1
  have h : Fixed B id C.starProjection (tolAt c b) := fun _ i₀ =>
    (z _ i₀).trans ((fee c a p).trans (monotone c f))
  have rank : finrank ℝ C ≤ c.r := by
    have m := hard C (fun _ i₀ => (h _ i₀).trans (monotone c e))
    have := C.finrank_add_finrank_orthogonal
    omega
  apply opNorm_le_bound _ (by positivity)
  intro x
  change ‖Pᗮ.starProjection (T x)‖ ≤ _
  have j := g.covers.dual rank h (show C.starProjection (T x) ∈ C from (C.orthogonalProjectionOnto _).prop) (by positivity)
  have k := (C.norm_starProjection_apply_le (T x)).trans (T.le_opNorm x)
  have n := (Cᗮ.starProjection*T).le_opNorm x
  rw [←starProjection_add_starProjection_orthogonal (K:=C) (T x),map_add]
  refine (norm_add_le _ _).trans ((add_le_add j (Pᗮ.norm_starProjection_apply_le _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (k.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))) (by positivity))
    (n.trans (mul_le_mul_of_nonneg_right w (norm_nonneg _)))).trans_eq ?_
  ring
end Growth.LeafPrices
end

/- Growth project. Field decomposition of a leaf.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
structure Leaf (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E) : Prop where
  alpha : Alphabet R
  dim : (finrank ℝ E:ℝ) ≤ c.B
  room : 102*c.r ≤ finrank ℝ H
  stay : Stays U H.starProjection R c.δ
  unsplit : ∀ W : Submodule ℝ E, W ≤ H → Stays U W.starProjection R (tolAt c 100000) →
    finrank ℝ W < c.r ∨ finrank ℝ H < finrank ℝ W + c.r

def level (h : ℕ) := 10000*h+3

structure Block (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E)
    (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) : Prop where
  stage : h ≤ 2
  sub : ∀ x, f x ∈ H
  dim : finrank ℝ H ≤ finrank ℝ F + h*c.r
  approx : Approx U f R J K (tolAt c (level h))

def IsScalar (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) :=
  ∀ T : F →L[ℝ] F, ‖T‖ ≤ 1 →
      Stays U (liftOp f T) R (tolAt c (level h+200)) →
      Fits T J K (c.r) (err c 20)

def Selected (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E)
    :=
  ∃ (h : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F),
      Block c R U H f J K h ∧ ScalarList J K ∧ IsScalar c R U f J K h


omit [FiniteDimensional ℝ F] in
theorem Block.size (b : Block c R U H f J K h) (a : Leaf c R U H) :
    (finrank ℝ F:ℝ) ≤ c.B := by
  have t := (TrackedBlocks.size b.sub).trans (Submodule.finrank_le H)
  exact (Nat.cast_le.mpr t).trans a.dim

omit [FiniteDimensional ℝ F] in
theorem Block.room (b : Block c R U H f J K h) (a : Leaf c R U H) :
    100*c.r ≤ finrank ℝ F := by
  have t := Nat.mul_le_mul_right c.r b.stage
  have p := a.room
  have u := b.dim
  omega

theorem Block.thin (b : Block c R U H f J K h) (a : Leaf c R U H)
    (t : Stays U (liftOp f P.starProjection) R (tolAt c 100000)) :
    finrank ℝ P < c.r ∨ finrank ℝ Pᗮ < c.r := by
  rw [lift_projection] at t
  have g := a.unsplit _ (TrackedBlocks.sub (P:=P) b.sub) t
  rw [map_rank] at g
  have := P.finrank_add_finrank_orthogonal
  have := TrackedBlocks.size b.sub
  omega
end Growth.LeafField
end
@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
theorem Block.test (b : Block c R U H f J K h)
    (a : Leaf c R U H)
    (d : ∀ x ∈ R, Shadows f (U x) (A x) (tolAt c (level h))) :
    ScalarTest R A (c.r) (tolAt c (level h+400))
      (tolAt c (level h+201)) (err c 50) (err c 20) := by
  have age : level h ≤ 20003 := by have := b.stage;unfold level;omega
  have v := b.size a
  have p := errors c v
  refine ⟨?_,c.pos,by have := b.room a;omega,(ep ..).le,
    rp ..,limit ..,?_,p.1,p.2⟩
  · intro P v₀
    apply b.thin a
    intro x hx
    apply ((d _ hx).commutator (ep ..).le P.starProjection_norm_le (v₀ _ hx)).trans
    exact (plus' c (by omega : level h ≤ level h+400)).trans
      (monotone c (by omega : level h+400+1 ≤ 100000))
  · exact (paid c (level h+201) v).1.trans (monotone c (by omega))

theorem restrict (d : ∀ x ∈ X, Shadows f (U x) (A x) (tolAt c (level h)))
    (p : ‖T‖ ≤ 1) (e : Stays U (liftOp f T) X (tolAt c (level h+200))) :
    Controlled X A T (tolAt c (level h+201)) :=
  TrackedBlocks.restrict d (ep ..).le p e (plus' c (by omega : level h ≤ level h+200))

theorem initial (a : Leaf c R U H) :
    Block c R U H H.subtypeₗᵢ 0 0 0 := by
  refine ⟨by decide,fun x => x.property,by simp,?_⟩
  have p : Stays U H.starProjection R (tolAt c 0) := by simpa [tolAt] using a.stay
  exact Approx.start p ((tiny c (by decide : 0 ≤ 100000)).trans_lt (by norm_num))
    (step c (by norm_num) (by decide))
end Growth.LeafField
end
@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
theorem Block.extend (b : Block c R U H f J K h) (m : h < 2)
    (a : Leaf c R U H)
    (d : ∀ x ∈ R, Shadows f (U x) (A x) (tolAt c (level h)))
    (e : Extension R A (c.r) (err c 50)
      (tolAt c (level h+201)) P T)
    (v : J = 0 ∨ Imaginary J ∧ P.starProjection*J = J*P.starProjection ∧
      T*J = -(J*T) ∧ Central R A J) :
    Block c R U H (f.comp P.subtypeₗᵢ) (compress P T) (compress P J) (h+1) := by
  refine ⟨m,fun x => b.sub x,?_,?_⟩
  · have p := e.small
    have z := P.finrank_add_finrank_orthogonal
    have w := b.dim
    rw [Nat.succ_mul]
    omega
  have u : R ⊆ R ^ c.B := by
    simpa only [pow_one] using (pow_subset_pow_right (s:=R) a.alpha.unit (show 1 ≤ c.B from c.bp))
  have t := (paid c (level h+201) (b.size a)).2
  have p := tiny c (by unfold level;omega : level h+201+160 ≤ 100000)
  apply (Approx.restrict d e (t.trans (p.trans (by norm_num))) v).follow u
  have z := plus c (by omega : level h ≤ level h+201+160)
  refine (mul_le_mul_of_nonneg_left (show tolAt c (level h)+2*correctionCost
    (finrank ℝ F) (err c 50) (tolAt c (level h+201)) ≤ tolAt c (level h+201+160+1)
    by linarith only [z,t]) (bp c).le).trans ?_
  rw [next]
  exact monotone c (by unfold level;omega)
end Growth.LeafField
end
@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
theorem Block.quaternion (b : Block c R U H f J K h)
    (a : Leaf c R U H)
    (p : Imaginary J) (q : Imaginary K) (w : K*J = -(J*K)) :
    Selected c R U H := by
  refine ⟨h,F,_,_,_,f,J,K,b,.inr (.inr ⟨p,q,w⟩),?_⟩
  intro Y t d
  obtain ⟨A,v,cj,ck⟩ := (b.approx).choose
  exact (b.test a v).quaternionic_case p cj q ck w (restrict v t d)

theorem Block.complex (b : Block c R U H f J 0 1)
    (a : Leaf c R U H)
    (p : Imaginary J) :
    Selected c R U H := by
  by_cases y : IsScalar c R U f J 0 1
  · exact ⟨1,F,_,_,_,f,J,0,b,.inr (.inl ⟨p,rfl⟩),y⟩
  unfold IsScalar at y
  push Not at y
  obtain ⟨Y,t,d,z⟩ := y
  obtain ⟨A,v,cj,_⟩ := (b.approx).choose
  obtain ⟨P,T,e,m,w⟩ := ((b.test a v).complex_case p cj (restrict v t d)).resolve_left z
  have x := b.extend (by decide) a v e (.inr ⟨p,m,w,cj⟩)
  exact x.quaternion a e.skew.restrict (p.restrict m) (by rw [compress_anti m w,neg_neg])

theorem select_field (a : Leaf c R U H) :
    Selected c R U H := by
  have b := initial a
  by_cases y : IsScalar c R U H.subtypeₗᵢ 0 0 0
  · exact ⟨0,H,_,_,_,H.subtypeₗᵢ,0,0,b,.inl ⟨rfl,rfl⟩,y⟩
  unfold IsScalar at y
  push Not at y
  obtain ⟨Y,t,d,z⟩ := y
  obtain ⟨A,v,_,_⟩ := (b.approx).choose
  obtain ⟨P,T,e⟩ := ((b.test a v).real_case (restrict v t d)).resolve_left z
  have x := b.extend (by decide) a v e (.inl rfl)
  have q : compress P (0 : H →L[ℝ] H) = 0 := by
    ext w
    rw [coe_compress]
    simp
  rw [q] at x
  exact x.complex a e.skew.restrict
end Growth.LeafField
end
@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
theorem Block.hard (b : Block c R U H f J K h)
    (a : Leaf c R U H) (t : Correspond U f R B J K (tolAt c (level h))) :
    Rotations.Rigid B op c.r (tolAt c (level h+400)) := by
  intro P g
  apply b.thin a
  have m := b.stage
  have y := (plus' c (by omega : level h ≤ level h+400)).trans
    (monotone c (by unfold level;omega : level h+400+1 ≤ 100000))
  exact fun _ hx => (FieldCapture.from_fixed t P.starProjection_norm_le g _ hx).trans y

theorem Block.catch_at (b : Block c R U H f J K h)
    (a : Leaf c R U H) (jk : ScalarList J K) :
    ∃ B P, Correspond U f R B J K (tolAt c (level h)) ∧
      Caught c (level h+30) B J K P ∧
      Stays U (liftOp f P.starProjection) R (tolAt c (level h+53)) := by
  obtain ⟨B,t⟩ := b.approx.letter a.alpha (ep ..).le
  have y := b.hard a t
  obtain ⟨P,g⟩ := LeafPrices.choose (a:=level h+30) jk t.linear (b.size a) (b.room a)
    (fun Q z => y Q (fun x hx => (z x hx).trans (monotone c (by omega))))
  exact ⟨B,P,t,g,fun _ hx => (FieldCapture.from_fixed t P.starProjection_norm_le g.fixed _ hx).trans
    (plus' c (by omega : level h ≤ level h+30+22))⟩
end Growth.LeafField
end
@[expose] public noncomputable section
namespace Growth.LeafField
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
theorem uniform (a : Leaf c R U H)
    (b : Block c R U H f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U f J K h)
    (t : Correspond U f R B J K (tolAt c (level h)))
    (g : Caught c (level h+30) B J K P)
    (n : ‖T‖ ≤ 1) (v : Fixed B id T (tolAt c (level h+20))) :
    ∃ M, Form J K M ∧ ‖M‖ ≤ 2 ∧ ‖Pᗮ.starProjection*(T-M)‖ ≤ 16*err c 1 := by
  have u := b.room a
  have y := b.size a
  have z := (plus' c (by omega : level h ≤ level h+20)).trans
    (monotone c (by omega : level h+20+1 ≤ level h+200))
  obtain ⟨d,e,k,l,w⟩ := sc T n (fun _ hx => (FieldCapture.from_fixed t n v _ hx).trans z)
  let M := (((d • (1:F →L[ℝ] F)+e • J)+k • K)+l • (J*K))
  have m : Form J K M := ⟨d,e,k,l,rfl⟩
  have q := c.pos
  have p := bound (m.scaled jk) w (by omega)
  have small : ‖M‖ ≤ 2 := by linarith only [p,n,(LeafPrices.cut c y).2,limit c 1]
  refine ⟨M,m,small,LeafPrices.away g y u (b.hard a t) (a:=level h+20) w
    ((norm_sub_le _ _).trans (by linarith only [n,small])) ?_ (by omega) (by omega)⟩
  intro x hx
  change ‖(T-M)*op x - op x*(T-M)‖ ≤ _
  rw [sub_mul,mul_sub,sub_sub_sub_comm,m.fixed (t.linear _ hx),sub_self,sub_zero]
  exact v _ hx
end Growth.LeafField
end

/- Growth project. Simultaneous control on translates of the selected field units.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShiftedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
def shiftSpace (O : Rot E) (f : F →ₗᵢ[ℝ] E) := O.toLinearIsometry.comp f
def member (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (i : Fin 4) :=
  liftOp f (units4 J K i)

theorem shift_eq (f : F →ₗᵢ[ℝ] E) (O : Rot E) (T : F →L[ℝ] F) :
    liftOp (shiftSpace O f) T = turn O (liftOp f T) := by
  have e : inc (shiftSpace O f) = (op O).comp (inc f) := rfl
  rw [liftOp,Rotations.down,e,adjoint_comp,adj_op]
  rfl

theorem member_norm (s : ScalarList J K) (f : F →ₗᵢ[ℝ] E) (i : Fin 4) :
    ‖member f J K i‖ ≤ 1 :=
  (lift_norm ..).trans (units4_bound s i)

omit [FiniteDimensional ℝ F] in
theorem unit_form (J K : F →L[ℝ] F) (i : Fin 4) : Form J K (units4 J K i) := by
  fin_cases i
  · exact ⟨1,0,0,0,by simp [units4]⟩
  · exact ⟨0,1,0,0,by simp [units4]⟩
  · exact ⟨0,0,1,0,by simp [units4]⟩
  · exact ⟨0,0,0,1,by simp [units4]⟩

theorem unit_adj (s : ScalarList J K) (i : Fin 4) :
    adjoint (units4 J K i) = if i = 0 then units4 J K i else -units4 J K i := by
  have z (M : F →L[ℝ] F) (a : M = 0 ∨ Imaginary M) : adjoint M = -M := by
    rcases a with rfl|p
    · simp
    exact p.skew
  obtain ⟨j,k,e⟩ := scalar_cases s
  fin_cases i <;> simp [units4,adj_id,transpose_mul,z _ j,z _ k,e]

theorem member_adj (s : ScalarList J K) (f : F →ₗᵢ[ℝ] E) (i : Fin 4) :
    adjoint (member f J K i) = if i = 0 then member f J K i else -member f J K i := by
  unfold member
  rw [lift_adjoint,unit_adj s]
  split
  · rfl
  ext x
  simp [lift_apply]

theorem member_move (s : ScalarList J K) (t : Approx U f X J K ε)
    (p : 0 ≤ ε) (i : Fin 4) :
    Stays U (member f J K i) X (2*ε) := by
  intro x hx
  obtain ⟨Z,g,y⟩ := t x hx
  have b : ‖units4 J K i*op Z-op Z*units4 J K i‖ ≤ 0 := by
    rw [(unit_form J K i).fixed y,sub_self,norm_zero]
  exact (Shadows.commutator g p (units4_bound s i) b).trans_eq (zero_add _)
end Growth.ShiftedUnits
end
@[expose] public noncomputable section
namespace Growth.ShiftedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
def PairEstimate (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (P : Submodule ℝ F)
    (N₁ N₂ : E →L[ℝ] E) (δ : ℝ) :=
  ∃ M, Form J K M ∧ ∀ x ∈ Pᗮ, ∀ y ∈ Pᗮ,
    |⟪N₁ (f x),N₂ (f y)⟫_ℝ - ⟪M x,y⟫_ℝ| ≤ δ*‖x‖*‖y‖

theorem of_bound (m : Form J K M)
    (a : ‖Pᗮ.starProjection*(pullOp f (adjoint N₂*N₁)-M)‖ ≤ δ) :
    PairEstimate f J K P N₁ N₂ δ := by
  refine ⟨M,m,?_⟩
  intro x _ y hy
  let T := Pᗮ.starProjection*(pullOp f (adjoint N₂*N₁)-M)
  have u : ⟪T x,y⟫_ℝ = ⟪N₁ (f x),N₂ (f y)⟫_ℝ - ⟪M x,y⟫_ℝ := by
    rw [show T x = Pᗮ.starProjection ((pullOp f (adjoint N₂*N₁)-M) x) by rfl,
      inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hy,sub_apply,
      inner_sub_left,pull_apply,Rotations.down,adjoint_inner_left,mul_apply_eq_comp,adjoint_inner_left]
    rfl
  rw [←u,←Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem PairEstimate.shift (e : PairEstimate f J K P (turn O⁻¹ N₁) (turn O⁻¹ N₂) δ) :
    PairEstimate (shiftSpace O f) J K P N₁ N₂ δ := by
  obtain ⟨M,g,h⟩ := e
  refine ⟨M,g,?_⟩
  intro x hx y hy
  have m := h _ hx _ hy
  rw [turn,turn,inv_inv] at m
  change |⟪O⁻¹ (N₁ (O (f x))),O⁻¹ (N₂ (O (f y)))⟫_ℝ - _| ≤ _ at m
  rw [LinearIsometryEquiv.inner_map_map] at m
  exact m

omit [FiniteDimensional ℝ E] in
theorem turn_comp (O V : Rot E) (N : E →L[ℝ] E) :
    turn O (turn V N) = turn (O*V) N := by
  simp only [turn,mul_inv_rev,map_mul,mul_assoc]
end Growth.ShiftedUnits
end
@[expose] public noncomputable section
namespace Growth.ShiftedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
theorem both (s : ScalarList J K) (t : Approx U f X J K (tolAt c i a))
    (sl : Slide R Y X (c.z^40) c.B) (m : g₀⁻¹*g₁ ∈ R^(c.z^40))
    (l : Fin 4) :
    Stays U (turn (U g₀)⁻¹ (member (shiftSpace (U g₁) f) J K l)) Y
      (tolAt c i (a+2)) := by
  rw [member,shift_eq,turn_comp,←map_inv,←map_mul]
  have u := QuietBrackets.Stays.up (member_move s t (ep ..).le l)
    (step c i (by norm_num : (2:ℝ) ≤ 10^15) le_rfl)
  exact TransportCuts.slide sl m u

theorem combine (p : ‖N₁‖ ≤ 1) (q : ‖N₂‖ ≤ 1) (e : Stays U N₁ X (tolAt c i (a+2)))
    (g : Stays U N₂ X (tolAt c i (a+2)))
    (t : Correspond U f X B J K (tolAt c i a)) :
    ‖pullOp f (adjoint N₂*N₁)‖ ≤ 1 ∧
      Fixed B id (pullOp f (adjoint N₂*N₁)) (tolAt c i (a+20)) := by
  have m := (adjoint.norm_map _).le.trans q
  have b := (norm_mul_le _ _).trans ((mul_le_mul m p (norm_nonneg _) zero_le_one).trans_eq
    (one_mul (1:ℝ)))
  refine ⟨(pull_norm ..).trans b,pull_error t b (δ:=2*tolAt c i (a+2)) ?_ ?_⟩
  · intro x h
    exact (commError_mul ((commError_adjoint _ _).le.trans (g _ h)) (e _ h) m p).trans_eq
      (by ring)
  linarith only [monotone c i (by omega : a ≤ a+2),step c i
    (by norm_num : (8:ℝ) ≤ 10^15) (by omega : a+2+1 ≤ a+20)]
end Growth.ShiftedUnits
end
@[expose] public noncomputable section
namespace Growth.ShiftedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
def Family (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (P : Submodule ℝ F) (δ : ℝ) :=
  ∀ x y z l m, PairEstimate (φ z) J K P (member (φ x) J K l) (member (φ y) J K m) δ

theorem family (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h)
    (t : Correspond U f (orbitAt c R ξ (start r h+1)) B J K (tolAt c i (level h)))
    (g : Caught c i (level h+30) B J K P)
    (price : ∀ x y, (ρ₀ x)⁻¹*ρ₀ y ∈ R^(c.z^40)) :
    Family (fun x => shiftSpace (U (ρ₀ x)) f) J K P (16*err c 1) := by
  intro x y z l m
  apply PairEstimate.shift
  have j := b.stage
  have sl := a.transport (k:=start r h) (j:=start r h+1) (by unfold start;omega)
    (by omega) (by unfold start;omega)
  have p := b.approx _ le_rfl (by omega)
  have v := both jk p sl (price z x) l
  have w := both jk p sl (price z y) m
  obtain ⟨n,d⟩ := combine ((turn_norm ..).le.trans (member_norm jk _ l))
    ((turn_norm ..).le.trans (member_norm jk _ m)) v w t
  obtain ⟨M,o,_,j⟩ := CommonRemainder.uniform s a b jk sc (by omega) (by omega) t g n d
  exact of_bound o j
end Growth.ShiftedUnits
end

/- Growth project. Orthogonal field lines and restrictions of the translated operators.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
def Apart (J K : F →L[ℝ] F) (x y : F) :=
  ∀ q : Fin 4, ⟪units4 J K q x,y⟫ = 0

theorem Apart.symm (p : Apart J K v w) (s : ScalarList J K) : Apart J K w v := by
  intro q
  rw [←adjoint_inner_right,unit_adj s]
  split
  · rw [real_inner_comm]
    exact p _
  rw [neg_apply,inner_neg_right,real_inner_comm,p _,neg_zero]

omit [FiniteDimensional ℝ F] in
theorem Apart.zero (p : Apart J K v w) (m : Form J K M) : ⟪M v,w⟫ = 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := m
  have x : ⟪v,w⟫ = 0 := p 0
  have y : ⟪J v,w⟫ = 0 := p 1
  have z : ⟪K v,w⟫ = 0 := p 2
  have t : ⟪(J*K) v,w⟫ = 0 := p 3
  simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_left,real_inner_smul_left,x,y,z,t,
    mul_zero,add_zero]

theorem skew_diag (m : adjoint M = -M) (v : F) : ⟪M v,v⟫ = 0 := by
  have e := M.adjoint_inner_left v v
  rw [m,neg_apply,inner_neg_left,real_inner_comm (M v) v] at e
  linarith

theorem dot (m : Form J K M) (s : ScalarList J K) :
    ∃ a : ℝ, ∀ v : F, ⟪M v,v⟫ = a*‖v‖^2 := by
  obtain ⟨a,b,c,d,rfl⟩ := m
  have y : adjoint J = -J := unit_adj s 1
  have z : adjoint K = -K := unit_adj s 2
  have t : adjoint (J*K) = -(J*K) := unit_adj s 3
  refine ⟨a,fun v => ?_⟩
  simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,skew_diag y,skew_diag z,skew_diag t,mul_zero,add_zero]

structure Frame (J K : F →L[ℝ] F) (C : Submodule ℝ F)
    (χ : Fin n → F) : Prop where
  mem : ∀ i, χ i ∈ C
  norm : ∀ i, ‖χ i‖ = 1
  orth : ∀ i j, i ≠ j → Apart J K (χ i) (χ j)
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
theorem unit (C : Submodule ℝ F) (p : 0 < finrank ℝ C) : ∃ x ∈ C, ‖x‖ = 1 := by
  let i : Fin (finrank ℝ C) := ⟨0,p⟩
  let b := stdOrthonormalBasis ℝ C
  exact ⟨_,(b i).prop,b.orthonormal.norm_eq_one i⟩

theorem frame (jk : ScalarList J K) (p : 4*n ≤ finrank ℝ C) :
    ∃ χ : Fin n → F, Frame J K C χ := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨χ,d⟩ := ih (by omega)
    let s := (univ : Finset (Fin 4 × Fin n)).image fun i => units4 J K i.1 (χ i.2)
    let P := Submodule.span ℝ (s : Set F)
    have r : finrank ℝ P ≤ 4*n := by
      refine (finrank_span_finset_le_card (R:=ℝ) s).trans (Finset.card_image_le.trans ?_)
      simp
    have t : 0 < finrank ℝ (C ⊓ Pᗮ : Submodule ℝ F) := by
      have v := finrank_sup_add_finrank_inf_eq C Pᗮ
      have u := Submodule.finrank_le (C ⊔ Pᗮ : Submodule ℝ F)
      have w := P.finrank_add_finrank_orthogonal
      omega
    obtain ⟨x,hx,u⟩ := unit _ t
    have m (i : Fin n) : Apart J K (χ i) x := by
      intro q
      exact hx.2 _ (Submodule.subset_span (show units4 J K q (χ i) ∈ s from
        mem_image.mpr ⟨(q,i),mem_univ _,rfl⟩))
    refine ⟨Fin.cons x χ,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact hx.1
      exact d.mem _
    · intro i
      cases i using Fin.cases
      · exact u
      exact d.norm _
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact (m _).symm jk
    · exact m _
    exact d.orth _ _ (fun e => h (congrArg Fin.succ e))
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem off (m : PairEstimate f J K P N₁ N₂ δ)
    (u : v ∈ Pᗮ) (p : ‖v‖ = 1) (y : w ∈ Pᗮ) (q : ‖w‖ = 1) (e : Apart J K v w) :
    |⟪N₁ (f v),N₂ (f w)⟫| ≤ δ := by
  obtain ⟨M,g,h⟩ := m
  have d := h _ u _ y
  rwa [e.zero g,p,q,mul_one,mul_one,sub_zero] at d

omit [FiniteDimensional ℝ E] in
theorem diag (m : PairEstimate f J K P N₁ N₂ δ) (jk : ScalarList J K)
    (u : v ∈ Pᗮ) (p : ‖v‖ = 1) (y : w ∈ Pᗮ) (q : ‖w‖ = 1) :
    |⟪N₁ (f v),N₂ (f v)⟫ - ⟪N₁ (f w),N₂ (f w)⟫| ≤ 2*δ := by
  obtain ⟨M,g,h⟩ := m
  obtain ⟨b,e⟩ := dot g jk
  have d := h _ u _ u
  have l := h _ y _ y
  rw [e,p,one_pow,mul_one,mul_one,mul_one] at d
  rw [e,q,one_pow,mul_one,mul_one,mul_one] at l
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp d,abs_le.mp l])
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
def diff (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (x y : I) (q : Fin 4) :=
  member (φ x) J K q - member (φ y) J K q

def CloseAt (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (P : Submodule ℝ F)
    (x y z : I) (q : Fin 4) (ε : ℝ) :=
  ∀ v ∈ Pᗮ, ‖v‖ = 1 → ‖diff φ J K x y q (φ z v)‖ ≤ ε

theorem small (h : CloseAt φ J K P u₀ u₁ u₂ ι₀ ε)
    (a : v ∈ Pᗮ) : ‖diff φ J K u₀ u₁ ι₀ (φ u₂ v)‖ ≤ ε*‖v‖ := by
  by_cases e : v = 0
  · simp [e]
  have b := norm_pos_iff.mpr e
  have y := h _ (Pᗮ.smul_mem ‖v‖⁻¹ a) (by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg b.le,inv_mul_cancel₀ b.ne'])
  rw [map_smul,map_smul,norm_smul,norm_inv,Real.norm_of_nonneg b.le,inv_mul_le_iff₀ b,mul_comm] at y
  exact y

omit [FiniteDimensional ℝ E] in
theorem sq_diff (y₀ y₁ : E) :
    ‖y₀-y₁‖^2 = ⟪y₀,y₀⟫-⟪y₀,y₁⟫-(⟪y₁,y₀⟫-⟪y₁,y₁⟫) := by
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]

theorem variation (m : Family φ J K P δ) (jk : ScalarList J K)
    (u : v ∈ Pᗮ) (p : ‖v‖ = 1) (y : w ∈ Pᗮ) (q : ‖w‖ = 1)
    (x₀ x₁ z : I) (l : Fin 4) :
    ‖diff φ J K x₀ x₁ l (φ z v)‖^2 ≤ ‖diff φ J K x₀ x₁ l (φ z w)‖^2 + 8*δ := by
  have e (x y₀) := abs_le.mp (diag (m x y₀ z l l) jk u p y q)
  rw [diff,sub_apply,sub_apply,sq_diff,sq_diff]
  linarith only [e x₀ x₀,e x₀ x₁,e x₁ x₀,e x₁ x₁]
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
theorem cross (m : Family φ J K P δ)
    (u : v ∈ Pᗮ) (p : ‖v‖ = 1) (y : w ∈ Pᗮ) (q : ‖w‖ = 1)
    (e : Apart J K v w) (x₀ x₁ z : I) (l : Fin 4) :
    |⟪diff φ J K x₀ x₁ l (φ z v),diff φ J K x₀ x₁ l (φ z w)⟫| ≤ 4*δ := by
  have a (x y₀) := abs_le.mp (off (m x y₀ z l l) u p y q e)
  rw [diff,sub_apply,sub_apply,inner_sub_left,inner_sub_right,inner_sub_right]
  apply abs_le.mpr
  constructor <;> linarith only [a x₀ x₀,a x₀ x₁,a x₁ x₀,a x₁ x₁]
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
theorem filterOne (P C : Submodule ℝ F) (f : F →L[ℝ] F) :
    ∃ D : Submodule ℝ F, D ≤ C ∧ finrank ℝ C ≤ finrank ℝ D+finrank ℝ P ∧
      ∀ v ∈ D, f v ∈ Pᗮ := by
  let G := (P.orthogonalProjectionOnto.comp f).toLinearMap
  refine ⟨C ⊓ LinearMap.ker G,inf_le_left,?_,?_⟩
  · have w := G.finrank_range_add_finrank_ker
    have u := Submodule.finrank_le (LinearMap.range G)
    have l := Submodule.finrank_le (C ⊔ LinearMap.ker G : Submodule ℝ F)
    have i := finrank_sup_add_finrank_inf_eq C (LinearMap.ker G)
    omega
  intro v hv
  have e : P.orthogonalProjectionOnto (f v) = 0 := hv.2
  have z : P.starProjection (f v) = 0 := congrArg Subtype.val e
  simpa only [z,sub_zero] using sub_starProjection_mem_orthogonal (K:=P) (f v)

def cutMap (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (x z : I) (q : Fin 4) :=
  (units4 J K q).comp ((Rotations.down (φ x)).comp (inc (φ z)))

theorem cutMap_norm (s : ScalarList J K) (x z : I) (l : Fin 4) (v : F) :
    ‖cutMap φ J K x z l v‖ ≤ ‖v‖ := by
  change ‖units4 J K l (Rotations.down (φ x) (φ z v))‖ ≤ _
  refine ((units4 J K l).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (units4_bound s l)).trans ?_)
  exact (Rotations.down_le ..).trans_eq ((φ z).norm_map _)
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
structure Row (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (P : Submodule ℝ F)
    (x y z : I) (q : Fin 4) (χ : Fin n → F) : Prop where
  base : Frame J K Pᗮ χ
  left : ∀ i, cutMap φ J K x z q (χ i) ∈ Pᗮ
  right : ∀ i, cutMap φ J K y z q (χ i) ∈ Pᗮ

theorem row (jk : ScalarList J K) (s : 4*n+3*finrank ℝ P ≤ finrank ℝ F)
    (φ : I → F →ₗᵢ[ℝ] E) (x y z : I) (q : Fin 4) :
    ∃ χ : Fin n → F, Row φ J K P x y z q χ := by
  obtain ⟨C,a,b,c⟩ := filterOne P Pᗮ (cutMap φ J K x z q)
  obtain ⟨D,d,e,f⟩ := filterOne P C (cutMap φ J K y z q)
  have := P.finrank_add_finrank_orthogonal
  obtain ⟨χ,h⟩ := frame jk (C:=D) (n:=n) (by omega)
  exact ⟨χ,⟨fun i => a (d (h.mem i)),h.norm,h.orth⟩,fun i => c _ (d (h.mem i)),fun i => f _ (h.mem i)⟩

theorem diff_adj (jk : ScalarList J K) (φ : I → F →ₗᵢ[ℝ] E) (x y : I)
    (q : Fin 4) (v : E) :
    ‖adjoint (diff φ J K x y q) v‖ = ‖diff φ J K x y q v‖ := by
  rw [diff,map_sub,member_adj jk,member_adj jk]
  split
  · rfl
  rw [neg_sub_neg,←neg_sub,neg_apply,norm_neg]
end Growth.FieldFrames
end
@[expose] public noncomputable section
namespace Growth.FieldFrames
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
theorem bound_diff (jk : ScalarList J K) (φ : I → F →ₗᵢ[ℝ] E) (x y z : I) (q : Fin 4)
    (m : ‖v‖ = 1) : ‖diff φ J K x y q (φ z v)‖ ≤ 2 := by
  have g (i) := ((member (φ i) J K q).le_opNorm (φ z v)).trans
    (mul_le_mul_of_nonneg_right (member_norm jk _ q) (norm_nonneg _))
  rw [diff,sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have p := g x
  have h := g y
  rw [(φ z).norm_map,m] at p h
  linarith only [p,h]

theorem Row.later (e : Row φ J K P u₀ u₁ u₂ ι₀ χ) (jk : ScalarList J K)
    (x y z : I) (q : Fin 4) (m : Fin n)
    (a : CloseAt φ J K P x y u₀ q ε) (b : CloseAt φ J K P x y u₁ q ε)
    (p : 0 ≤ ε) (l : ‖v‖ = 1) :
    |⟪diff φ J K u₀ u₁ ι₀ (φ u₂ (χ m)),diff φ J K x y q (φ z v)⟫| ≤ 2*ε := by
  let w := diff φ J K u₀ u₁ ι₀ (φ u₂ (χ m))
  have g : ‖diff φ J K x y q w‖ ≤ 2*ε := by
    have k (i) := (cutMap_norm (φ:=φ) jk i u₂ ι₀ (χ m)).trans_eq (e.base.norm _)
    have d : w = φ u₀ (cutMap φ J K u₀ u₂ ι₀ (χ m)) - φ u₁ (cutMap φ J K u₁ u₂ ι₀ (χ m)) := rfl
    rw [d,map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((small a (e.left _)).trans (mul_le_of_le_one_right p (k _)))
      ((small b (e.right _)).trans (mul_le_of_le_one_right p (k _))))
  change |⟪w,diff φ J K x y q (φ z v)⟫| ≤ _
  rw [←adjoint_inner_left,←Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  rw [diff_adj jk,(φ z).norm_map,l,mul_one]
  exact g
end Growth.FieldFrames
end

/- Growth project. Regular subspace in one leaf.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.UniformLeaf
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
def width (c : LeafPrices.Plan) := 32*err c 1

def Regular (c : LeafPrices.Plan) (R : Finset Γ) (U : Γ →* Rot E)
    (S₀ : Submodule ℝ E) :=
  ∃ (u : E) (χ : Fin 4 → E), u ∈ S₀ ∧ ‖u‖ = 1 ∧
    ∀ N : E →L[ℝ] E, ‖N‖ ≤ 1 → Stays U N R c.δ →
      (∀ x ∈ S₀, ‖x‖ = 1 → |⟪N x,x⟫-⟪N u,u⟫| ≤ width c) ∧
      ((∀ i, ⟪N u,χ i⟫ = 0) → ∀ x ∈ S₀, ∀ y ∈ S₀,
        |⟪N x,y⟫| ≤ width c*‖x‖*‖y‖)

def Models (f : F →ₗᵢ[ℝ] E) (P : Submodule ℝ F) (N : E →L[ℝ] E) (M : F →L[ℝ] F)
    (δ : ℝ) :=
  ∀ x ∈ Pᗮ, ∀ y ∈ Pᗮ, |⟪N (f x),f y⟫ - ⟪M x,y⟫| ≤ δ*‖x‖*‖y‖

theorem parse (a : ‖Pᗮ.starProjection*(pullOp f N-M)‖ ≤ δ) : Models f P N M δ := by
  intro x _ y hy
  let T := Pᗮ.starProjection*(pullOp f N-M)
  have u : ⟪T x,y⟫ = ⟪N (f x),f y⟫ - ⟪M x,y⟫ := by
    rw [show T x = Pᗮ.starProjection ((pullOp f N-M) x) by rfl,
      inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hy,sub_apply,
      inner_sub_left,pull_apply,Rotations.down,adjoint_inner_left]
    rfl
  rw [←u,←Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) (norm_nonneg _))

theorem field_mem (s : ScalarList J K) (g : forbidden J K P = P) (m : Form J K M)
    (p : v ∈ Pᗮ) : M v ∈ Pᗮ := by
  have y := Front.field_project s g (N:=M) m
  have e : Pᗮ.starProjection = 1-P.starProjection := by
    ext x
    rw [sub_apply,one_apply_eq_self]
    exact eq_sub_iff_add_eq'.mpr (P.starProjection_add_starProjection_orthogonal x)
  have t : Pᗮ.starProjection*M = M*Pᗮ.starProjection := by
    rw [e,sub_mul,mul_sub,one_mul,mul_one,y]
  apply starProjection_eq_self_iff.mp
  change (Pᗮ.starProjection*M) v = _
  rw [t,mul_apply_eq_comp,starProjection_eq_self_iff.mpr p]
end Growth.UniformLeaf
end
@[expose] public noncomputable section
namespace Growth.UniformLeaf
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
omit [FiniteDimensional ℝ E] in
theorem diagonal (s : ScalarList J K) (m : Form J K M)
    (d : Models f P N M (16*err c 1))
    (p : v ∈ Pᗮ) (o : ‖v‖ = 1) (q : w ∈ Pᗮ) (w₀ : ‖w‖ = 1) :
    |⟪N (f w),f w⟫-⟪N (f v),f v⟫| ≤ width c := by
  obtain ⟨a,y⟩ := dot m s
  have t := d v p v p
  have u := d w q w q
  rw [y,o,one_pow,mul_one,mul_one,mul_one] at t
  rw [y,w₀,one_pow,mul_one,mul_one,mul_one] at u
  rw [width]
  refine (abs_sub_le _ a _).trans ?_
  rw [abs_sub_comm a]
  linarith only [t,u]

theorem control (s : ScalarList J K) (g : forbidden J K P = P) (m : Form J K M)
    (d : Models f P N M (16*err c 1)) (p : v ∈ Pᗮ) (o : ‖v‖ = 1)
    (u : ∀ i : Fin 4, ⟪N (f v),f (units4 J K i v)⟫ = 0) : ‖M‖ ≤ 16*err c 1 := by
  have b : Apart J K v (Rotations.down f (N (f v))) := by
    intro i
    rw [real_inner_comm,Rotations.down,adjoint_inner_left]
    exact u i
  have e := b.zero m
  rw [real_inner_comm,Rotations.down,adjoint_inner_left] at e
  have h := d v p (M v) (field_mem s g m p)
  change ⟪N (f v),f (M v)⟫ = 0 at e
  rw [e,zero_sub,abs_neg,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),
    o,mul_one,pow_two] at h
  have y := scaled_lower (m.scaled s) v
  rw [o,mul_one] at y
  apply y.trans
  rcases (norm_nonneg (M v)).eq_or_lt with z|z
  · rw [←z];have := rp c 1;positivity
  exact le_of_mul_le_mul_right h z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem off (d : Models f P N M (16*err c 1))
    (h : ‖M‖ ≤ 16*err c 1) (p : v ∈ Pᗮ) (q : w ∈ Pᗮ) :
    |⟪N (f v),f w⟫| ≤ width c*‖f v‖*‖f w‖ := by
  rw [f.norm_map,f.norm_map,width]
  have g := abs_sub_le ⟪N (f v),f w⟫ ⟪M v,w⟫ 0
  rw [sub_zero,sub_zero] at g
  apply g.trans
  have e := (abs_real_inner_le_norm (M v) w).trans
    (mul_le_mul_of_nonneg_right ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  linarith only [e,d v p w q]
end Growth.UniformLeaf
end
@[expose] public noncomputable section
namespace Growth.UniformLeaf
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
theorem regular (a : Leaf c R U H) (b : Block c R U H f J K h)
    (s : ScalarList J K) (sc : IsScalar c R U f J K h)
    (t : Correspond U f R B J K (tolAt c (LeafField.level h)))
    (g : Caught c (LeafField.level h+30) B J K P) :
    Regular c R U (Pᗮ.map f.toLinearMap) := by
  have m := b.room a
  have p := g.rank
  have j := P.finrank_add_finrank_orthogonal
  have r := c.pos
  let e := stdOrthonormalBasis ℝ Pᗮ
  let i : Fin (finrank ℝ Pᗮ) := ⟨0,by omega⟩
  let v : F := e i
  have mem : v ∈ Pᗮ := (e i).property
  have o : ‖v‖ = 1 := e.orthonormal.1 i
  refine ⟨f v,fun k => f (units4 J K k v),Submodule.mem_map.mpr ⟨v,mem,rfl⟩,
    (f.norm_map v).trans o,fun N n d => ?_⟩
  have u : c.δ + 6*tolAt c (LeafField.level h) ≤ tolAt c (LeafField.level h+20) := by
    have w := monotone c (Nat.zero_le (LeafField.level h))
    rw [tolAt,pow_zero,one_mul] at w
    linarith only [w,step c (by norm_num : (7:ℝ) ≤ 10^15)
      (by omega : LeafField.level h+1 ≤ LeafField.level h+20)]
  obtain ⟨M,k,_,z⟩ := LeafField.uniform a b s sc t g
    ((pull_norm _ _).trans n) (pull_error t n d u)
  have model := parse z
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hx
    change ‖f w‖ = 1 → _
    rw [f.norm_map]
    exact diagonal s k model mem o hw
  intro l x hx y hy
  obtain ⟨v₁,h₁,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v₂,h₂,rfl⟩ := Submodule.mem_map.mp hy
  exact off model (control s g.field k model mem o l) h₁ h₂
end Growth.UniformLeaf
end
@[expose] public noncomputable section
namespace Growth.UniformLeaf
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks
variable {a b d l : ℕ} {x y : ℝ}
open Rotations.Sketch CommonRemainder ContinuousLinearMap
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
open LeafPrices
variable {c : LeafPrices.Plan}
open LeafField FieldFrames ShiftedUnits TransportCuts
open scoped RealInnerProductSpace
variable {N : E →L[ℝ] E} {S₀ S₁ : Submodule ℝ E} {u u₀ u₁ : E}
theorem choose (a : Leaf c R U H) :
    ∃ S₀ : Submodule ℝ E, S₀ ≤ H ∧ c.r ≤ finrank ℝ S₀ ∧
      Regular c R U S₀ ∧ finrank ℝ (S₀ᗮ ⊓ H : Submodule ℝ E) ≤ 3*c.r ∧
      Stays U (S₀ᗮ ⊓ H : Submodule ℝ E).starProjection R (tolAt c 100000) := by
  obtain ⟨h,F,_,_,_,f,J,K,b,s,sc⟩ := select_field a
  obtain ⟨B,P,t,g,z⟩ := b.catch_at a s
  let S₀ := Pᗮ.map f.toLinearMap
  have q : S₀ ≤ H := TrackedBlocks.sub b.sub
  have m := b.room a
  have p := g.rank
  have j := P.finrank_add_finrank_orthogonal
  have v := Nat.mul_le_mul_right c.r b.stage
  have y := b.dim
  have d : finrank ℝ S₀ = finrank ℝ Pᗮ := map_rank ..
  refine ⟨S₀,q,by omega,regular a b s sc t g,?_,?_⟩
  · have := Submodule.finrank_add_inf_finrank_orthogonal q
    omega
  let e := LeafField.level h
  have f₀ : liftOp f P.starProjection + S₀.starProjection =
      (LinearMap.range f.toLinearMap).starProjection := by
    unfold S₀
    rw [←lift_projection]
    have r : liftOp f 1 = (LinearMap.range f.toLinearMap).starProjection := by
      have y : (⊤ : Submodule ℝ F).starProjection = 1 := by
        ext w
        exact Submodule.starProjection_eq_self_iff.mpr (by simp)
      rw [←y,lift_projection]
      exact congrArg (fun Z : Submodule ℝ E => Z.starProjection) (Submodule.map_top _)
    rw [←r]
    ext x
    simp only [add_apply,lift_apply,←map_add,starProjection_add_starProjection_orthogonal,
      one_apply_eq_self]
  have t₀ := b.approx.range (ep ..).le
  have t₁ := SplittingTimes.minus f₀ z t₀
  have t₂ := SplittingTimes.minus (SplittingTimes.together q) t₁ a.stay
  apply QuietBrackets.Stays.up t₂
  have x := monotone c (Nat.zero_le e)
  rw [tolAt,pow_zero,one_mul] at x
  have t₃ := step c (by norm_num : (4:ℝ) ≤ 10^15)
    (by have := b.stage;unfold e LeafField.level;omega : e+53+1 ≤ 100000)
  have t₄ := monotone c (by omega : e ≤ e+53)
  change c.δ+(2*tolAt c e+tolAt c (e+53)) ≤ _
  linarith only [x,t₃,t₄]
end Growth.UniformLeaf
end
