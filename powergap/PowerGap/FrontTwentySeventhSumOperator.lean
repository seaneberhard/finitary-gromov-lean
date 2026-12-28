/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhForbidCuts

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A Hilbert--Schmidt bound for the energy of arbitrary mixtures with unit weight. -/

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

theorem raw_gram (x : A₀ → E) :
    ‖raw x‖^2 = ∑ i, ∑ j, ⟪x j,x i⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner]
  exact sum_congr rfl fun _ _ => raw_energy _ _

theorem raw_unit {x : A₀ → E} (en : ∑ i, ‖x i‖^2 ≤ 1) :
    ‖raw x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (raw_sq x).trans ((mul_le_of_le_one_right (norm_nonneg _) en).trans (raw_small x en))

theorem weighted_energy {x : A₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ → E}
    (ex : ∑ i, ‖x i‖^2 ≤ 1) (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, y j = ∑ i, c j i • x i) :
    (∑ j, ‖y j‖^2)^2 ≤ ‖raw y‖ := by
  have eq : ∑ j, ‖y j‖^2 = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (raw_unit ex))

end

/-! Tracing out one coordinate costs at most its dimension in squared Hilbert--Schmidt norm. -/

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

theorem trace_loss (y : B₀ × C₀ → E) :
    ‖raw (fun j => (WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E))‖^2 ≤
    (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  classical
  rw [raw_gram,raw_gram,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun k j => ∑ l, ⟪y (j,l),y (i,k)⟫^2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C₀ => (1:ℝ)) (fun k => ⟪y (j,k),y (i,k)⟫)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  exact single_le_sum (f:=fun l => ⟪y (j,l),y (i,k)⟫^2)
    (fun _ _ => sq_nonneg _) (mem_univ k)

omit [FiniteDimensional ℝ E] in
theorem tuple_energy (y : B₀ × C₀ → E) :
    ∑ j, ‖(WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E)‖^2 =
      ∑ p, ‖y p‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]

end

/-! The lower bound for the twice-contracted tensor uses only two energy estimates. -/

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

structure Mixing (x : A₀ × C₀ → E) (c : B₀ → A₀ → ℝ) (y : B₀ × C₀ → E) : Prop where
  source : ∑ i, ‖x i‖^2 ≤ 1
  weights : ∑ j, ∑ i, c j i ^ 2 ≤ 1
  formula : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)

theorem Mixing.lower {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) :
    (∑ p, ‖y p‖^2)^4 ≤ (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  let v (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)
  let w (j : B₀) : Rows C₀ E := WithLp.toLp 2 fun k => y (j,k)
  have ex : ∑ i, ‖v i‖^2 ≤ 1 := (tuple_energy x).le.trans h.source
  have e : ∀ j, w j = ∑ i, c j i • v i := by
    intro j
    ext k
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← tuple_energy y]
  exact (pow_le_pow_left₀ (sq_nonneg _) (weighted_energy ex h.weights e) 2).trans (trace_loss y)

end

/-! Cauchy--Schwarz for the source and coefficient arrays, with the unnormalized energy retained. -/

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

omit [FiniteDimensional ℝ E] in
theorem weight_vector (c : A₀ → ℝ) (x : A₀ → E) :
    ‖∑ i, c i • x i‖^2 ≤ (∑ i, c i^2)*(∑ i, ‖x i‖^2) := by
  have h := norm_sum_le (s:=univ) (fun i => c i • x i)
  have e := (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [norm_smul] at e
  refine e.trans ?_
  simpa only [Real.norm_eq_abs,sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖x i‖)

omit [FiniteDimensional ℝ E] in
theorem mixture_mono {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (cost : ∑ j, ∑ i, c j i^2 ≤ 1) (mix : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ ∑ i, ‖x i‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine le_trans (b:=(∑ j, ∑ i, c j i^2)*(∑ i, ∑ k, ‖x (i,k)‖^2)) ?_
    (mul_le_of_le_one_left (by positivity) cost)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mix]
  exact weight_vector (c j) (fun i => x (i,k))

omit [FiniteDimensional ℝ E] in
theorem Mixing.linear {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) (L : E →ₗ[ℝ] F) :
    ∑ j, ‖L (y j)‖^2 ≤ ∑ i, ‖L (x i)‖^2 := by
  exact mixture_mono (x:=L ∘ x) (y:=L ∘ y) h.weights
    (fun j k => by simp only [Function.comp_apply,h.formula,map_sum,map_smul])

end

/-! Equivalent forms of a covariance norm bound, used for flattening a tensor. -/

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

def FrameBound (x : A₀ → E) (a : ℝ) : Prop :=
  ∀ u, ∑ i, ⟪x i,u⟫^2 ≤ a*‖u‖^2

omit [FiniteDimensional ℝ E] in
theorem sq_inner_bound (u v : E) :
    ⟪u,v⟫^2 ≤ ‖u‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u v) 2

omit [FiniteDimensional ℝ E] in
theorem FrameBound.of_sum {x : A₀ → E} (p : 0 ≤ a)
    (op : ∀ f : A₀ → ℝ, ‖∑ i, f i • x i‖^2 ≤ a * ∑ i, f i^2) : FrameBound x a := by
  intro u
  let f := fun i => ⟪x i,u⟫
  change (∑ i, f i ^ 2) ≤ a*‖u‖^2
  have e : ⟪∑ i, f i • x i,u⟫ = ∑ i, f i^2 := by
    simp only [f,sum_inner,real_inner_smul_left,sq]
  have h := (sq_inner_bound _ u).trans (mul_le_mul_of_nonneg_right (op f) (sq_nonneg _))
  rw [e,sq (∑ i, f i^2),mul_right_comm a] at h
  by_cases q : ∑ i, f i^2 = 0
  · rw [q];positivity
  exact le_of_mul_le_mul_right h
    (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm q))

theorem FrameBound.op {x : A₀ → E} (h : FrameBound x a) (p : 0 ≤ a) :
    ‖mat (raw x)‖ ≤ a := by
  apply bilinear_cap _ p
  intro f g
  rw [raw_at,sum_inner,mul_sum,mul_add]
  refine (sum_le_sum (g:=fun i => ⟪x i,f⟫^2 + ⟪x i,g⟫^2) fun i _ => ?_).trans ?_
  · rw [real_inner_smul_left]
    linarith only [sq_nonneg (⟪x i,f⟫-⟪x i,g⟫)]
  rw [sum_add_distrib]
  exact add_le_add (h f) (h g)

end

/-! A bound on a single source slot controls the joint covariance of the mixed rows. -/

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

def Across (x : A₀ × C₀ → E) (a : ℝ) := ∀ f : C₀ → ℝ,
  ∑ i, ‖∑ k, f k • x (i,k)‖^2 ≤ a * ∑ k, f k^2

variable {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem Mixing.slices (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) (j : B₀) :
    FrameBound (fun k => y (j,k)) ((∑ i, c j i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • y (j,k) = ∑ i, c j i • ∑ k, f k • x (i,k) := by
    simp only [h.formula,smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector (c j) (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (g f) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem Mixing.frame (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) :
    FrameBound y a := by
  intro z
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => h.slices p g j z).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p h.weights) (sq_nonneg _)

end

/-! The three operator estimates for an array after mixing its columns. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

structure SliceFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop where
  left : ∀ u, ∑ i, ‖adjoint (mat (z i)) u‖^2 ≤ a*‖u‖^2
  right : ∀ u, ∑ i, ‖mat (z i) u‖^2 ≤ a*‖u‖^2

structure TripleFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop extends SliceFlat z a where
  pos : 0 ≤ a
  joint : FrameBound z a

theorem Mixing.slots (h : Mixing x c y) (p : 0 ≤ a) (bound : SliceFlat x a)
    (g : Across x a) : TripleFlat y a := by
  refine ⟨⟨fun u => ?_,fun u => ?_⟩,p,h.frame p g⟩
  · refine le_trans (mixture_mono (x:=fun i => adjoint (mat (x i)) u)
      (y:=fun j => adjoint (mat (y j)) u) h.weights ?_) (bound.left u)
    intro j k
    simp [h.formula,map_sum,map_smul,_root_.sum_apply]
  refine le_trans (mixture_mono (x:=fun i => mat (x i) u)
    (y:=fun j => mat (y j) u) h.weights ?_) (bound.right u)
  intro j k
  simp only [h.formula,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! The row-operator inequality that controls the two crossed flattenings. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

omit [FiniteDimensional ℝ E] in
theorem sum_inner_square (v w : A₀ → E) :
    (∑ i, ⟪v i,w i⟫)^2 ≤ (∑ i, ‖v i‖^2)*(∑ i, ‖w i‖^2) := by
  have h := sq_inner_bound (WithLp.toLp 2 v : Rows A₀ E) (WithLp.toLp 2 w)
  simpa only [← real_inner_self_eq_norm_sq,PiLp.inner_apply] using h

theorem operator_sum (M : A₀ → E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ u, ∑ i, ‖adjoint (M i) u‖^2 ≤ a*‖u‖^2) (v : A₀ → E) :
    ‖∑ i, M i (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  let y := ∑ i, M i (v i)
  have e : ∑ i, ⟪v i,adjoint (M i) y⟫ = ‖y‖^2 := by
    simp only [adjoint_inner_right,← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have b := (sum_inner_square v (fun i => adjoint (M i) y)).trans
    (mul_le_mul_of_nonneg_left (h y) (by positivity))
  rw [e,sq (‖y‖^2),← mul_assoc,mul_comm _ a] at b
  change ‖y‖^2 ≤ _
  by_cases f : ‖y‖ = 0
  · rw [f,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg p (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right b (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm f)) _)

theorem TripleFlat.row (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, mat (z i) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 :=
  operator_sum (fun i => mat (z i)) t.pos t.left v

theorem TripleFlat.column (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, adjoint (mat (z i)) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  apply operator_sum _ t.pos
  simpa only [adjoint_adjoint] using t.right

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
