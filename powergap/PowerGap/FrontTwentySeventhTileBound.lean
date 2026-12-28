/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSumOperator

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A four-slot tensor given by the covariance of the matrix slices. -/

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

def doubleRow (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) :=
  ∑ l, ⟪mat (z l) (b₀ j),b₀ k⟫ • mat (z l) (b₀ i)

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E)

theorem double_pairing (i j k l : D₀) :
    ⟪doubleRow b₀ z i j k,b₀ l⟫ = ⟪doubleRow b₀ z j i l,b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_vector (i j k : D₀) :
    doubleRow b₀ z i j k = mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [doubleRow,raw_at,map_sum,map_smul,_root_.sum_apply,smul_apply,mat_inner]

theorem double_left (v : D₀ → E) (j k : D₀) :
    ∑ i, ⟪doubleRow b₀ z i j k,v i⟫ = ⟪mat (mat (raw z) (pack b₀ v)) (b₀ j),b₀ k⟫ := by
  simp only [double_vector,← pack_at b₀ v]
  rw [← pair_inner b₀]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),pack b₀ v⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (pack b₀ v)⟫ := raw_symm z _ _
  rw [h,mat_inner]
  exact real_inner_comm (mat (raw z) (pack b₀ v)) (b₀ k ⊗ₜ[ℝ] b₀ j)

end

/-! The mass and the first two-by-two flattening of the order-four tensor. -/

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

theorem double_mass (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) :
    ∑ i, ∑ j, ∑ k, ‖doubleRow b₀ z i j k‖^2 = ‖raw z‖^2 := by
  rw [sum_comm,pair_norm (b₀.tensorProduct b₀),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',pair_norm b₀]
  simp only [double_vector]

theorem TripleFlat.direct (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ j, ∑ k, (∑ i, ⟪doubleRow b₀ z i j k,v i⟫)^2 ≤ a^2 * ∑ i, ‖v i‖^2 := by
  simp only [double_left,b₀.sum_sq_inner_left]
  rw [← pair_norm b₀,← pack_norm b₀,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mat (raw z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (t.joint.op t.pos) (norm_nonneg _))) 2

end

/-! Coordinate formulas for the two crossed pairings of the four slots. -/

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

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (v : D₀ → E)

def hit (i : D₀) (l : A₀) :=
  adjoint (mat (pack b₀ v)) (mat (z l) (b₀ i))

omit [Fintype A₀] in
theorem hit_eval (i j : D₀) (l : A₀) :
    ⟪b₀ j,hit b₀ z v i l⟫ = ⟪mat (z l) (b₀ i),v j⟫ := by
  rw [hit,adjoint_inner_right,pack_at,real_inner_comm]

theorem double_middle (i k : D₀) :
    ∑ j, ⟪doubleRow b₀ z i j k,v j⟫ =
    ⟪∑ l, mat (z l) (hit b₀ z v i l),b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← b₀.sum_repr' (hit b₀ z v i l)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hit_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_last (i j : D₀) :
    ∑ k, ⟪doubleRow b₀ z i j k,v k⟫ =
    ⟪∑ l, adjoint (mat (z l)) (hit b₀ z v i l),b₀ j⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [adjoint_inner_left,real_inner_comm (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  rw [← b₀.sum_inner_mul_inner (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  simp only [hit_eval]

end

/-! Both crossed flattenings have norm at most the single-slot bound. -/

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

theorem TripleFlat.hit_total (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ l, ‖hit b₀ z v i l‖^2 ≤ a * ∑ i, ‖v i‖^2 := by
  have e (i l) : ‖hit b₀ z v i l‖^2 =
      ∑ j, ⟪b₀ i,adjoint (mat (z l)) (v j)⟫^2 := by
    rw [← b₀.sum_sq_inner_right (hit b₀ z v i l)]
    simp only [hit_eval,adjoint_inner_right]
  simp only [e]
  rw [sum_comm,mul_sum]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact sum_le_sum fun j _ => t.left (v j)

theorem TripleFlat.middle (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ k, (∑ j, ⟪doubleRow b₀ z i j k,v j⟫)^2 ≤ a^2 * ∑ j, ‖v j‖^2 := by
  simp only [double_middle,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.row (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

theorem TripleFlat.last (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ j, (∑ k, ⟪doubleRow b₀ z i j k,v k⟫)^2 ≤ a^2 * ∑ k, ‖v k‖^2 := by
  simp only [double_last,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.column (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

end

/-! Each marginal of the squared two-slot covariance is bounded by the square of the slot bound. -/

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

theorem TripleFlat.first_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (u ⊗ₜ[ℝ] b₀ i)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (u ⊗ₜ[ℝ] b₀ i) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,u ⊗ₜ[ℝ] b₀ i⟫ = ⟪b₀ i,adjoint (mat (z l)) u⟫ := by
    rw [adjoint_inner_right,mat_inner]
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact t.left u

theorem TripleFlat.next_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (b₀ i ⊗ₜ[ℝ] u)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (b₀ i ⊗ₜ[ℝ] u) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,b₀ i ⊗ₜ[ℝ] u⟫ = ⟪mat (z l) u,b₀ i⟫ := (mat_inner _ _ _).symm
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_left]
  exact t.right u

theorem double_flip (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) (u : E) :
    ⟪doubleRow b₀ z i j k,u⟫ = ⟪mat (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ j),b₀ k⟫ := by
  rw [double_vector,mat_inner]
  conv_rhs => rw [mat_inner]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),u ⊗ₜ[ℝ] b₀ i⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (u ⊗ₜ[ℝ] b₀ i)⟫ := raw_symm z _ _
  rw [h]
  exact real_inner_comm (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ k ⊗ₜ[ℝ] b₀ j)

theorem TripleFlat.output (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E) (u : E) :
    ∑ i, ∑ j, ∑ k, ⟪doubleRow b₀ z i j k,u⟫^2 ≤ a^2*‖u‖^2 := by
  simp only [double_flip,b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.first_sq b₀ u

end

/-! Synthesis in the three input coordinates of the double contraction. -/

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

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (g : D₀ → ℝ)

def lin (b : OrthonormalBasis D₀ ℝ E) (f : D₀ → ℝ) := ∑ i, f i • b i

omit [FiniteDimensional ℝ E] in
theorem lin_entry (i : D₀) : ⟪b₀ i,lin b₀ g⟫ = g i := by
  classical
  rw [lin,inner_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,b₀.orthonormal.norm_eq_one,
      one_pow,mul_one]
  intro j _ h
  rw [real_inner_smul_right,b₀.orthonormal.2 (Ne.symm h),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem lin_norm : ‖lin b₀ g‖^2 = ∑ i, g i^2 := by
  rw [← b₀.sum_sq_inner_right (lin b₀ g)]
  simp only [lin_entry]

theorem double_first_vector (j k : D₀) :
    ∑ i, g i • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (lin b₀ g) := by
  simp only [lin,map_sum,map_smul,double_vector]

theorem double_second_vector (i k : D₀) :
    ∑ j, g j • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] lin b₀ g)) (b₀ i) := by
  simp only [lin,tmul_sum,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

theorem double_third_vector (i j : D₀) :
    ∑ k, g k • doubleRow b₀ z i j k =
      mat (mat (raw z) (lin b₀ g ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [lin,sum_tmul,TensorProduct.smul_tmul,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

end

/-! All three input directions obey the same covariance bound as the output direction. -/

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

variable (b₀ : OrthonormalBasis D₀ ℝ E) (g : D₀ → ℝ)

theorem TripleFlat.first_vector (t : TripleFlat z a) :
    ∑ j, ∑ k, ‖∑ i, g i • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ i, g i^2 := by
  have h (j k l : D₀) :
      ⟪∑ i, g i • doubleRow b₀ z i j k,b₀ l⟫ =
      ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫ := by
    rw [← double_second_vector]
    simp only [sum_inner,real_inner_smul_left]
    exact sum_congr rfl fun i _ => congrArg (fun w => g i*w) (double_pairing b₀ z i j k l)
  have m (j k) :
      ‖∑ i, g i • doubleRow b₀ z i j k‖^2 =
      ∑ l, ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫^2 := by
    rw [← b₀.sum_sq_inner_left (∑ i, g i • doubleRow b₀ z i j k)]
    simp only [h]
  simp only [m]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm,← lin_norm b₀ g]
  simp only [b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.middle_vector (t : TripleFlat z a) :
    ∑ i, ∑ k, ‖∑ j, g j • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ j, g j^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_second_vector,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.last_vector (t : TripleFlat z a) :
    ∑ i, ∑ j, ‖∑ k, g k • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ k, g k^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_third_vector,← pair_norm b₀]
  exact t.first_sq b₀ _

end

/-! Bound a selected purity using a norm estimate tested against an arbitrary row of vectors. -/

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

theorem tile_bound [FiniteDimensional ℝ F] {e : (Ω → D₀) ≃ A₀ × B₀}
    (fit : Cooperates o e) (b : OrthonormalBasis A₀ ℝ F) (p : 0 ≤ a)
    (h : FrameBound (tile e b u) a) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  rw [block_purity (split_cooperates o),← block_purity fit,tile_purity e b]
  exact (raw_sq _).trans ((mul_le_mul_of_nonneg_right (h.op p)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by rw [tile_total]))

theorem vector_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ v : A₀ → E, ∑ j, (∑ i, ⟪g i j,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun A₀ ℝ
  apply tile_bound fit b p
  intro Y
  have h (j) : ⟪tile e b u j,Y⟫ = ∑ i, ⟪g i j,mat Y (b i)⟫ := by
    rw [pair_inner b]
    simp only [tile,pack_at,eq,Equiv.apply_symm_apply]
  simp only [h]
  rw [pair_norm b]
  exact test (fun i => mat Y (b i))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
