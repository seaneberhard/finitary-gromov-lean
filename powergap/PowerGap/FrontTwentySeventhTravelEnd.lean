/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTravelDesign

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A nonnegative trace polynomial detects a large singular value. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def tailTrace (M : E →L[ℝ] E) (k : ℕ) := realTr ((adjoint M*M)^k)

theorem tail_trace_data (M : E →L[ℝ] E) (k : ℕ) :
    ∃ a : Fin (finrank ℝ E) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ ‖M‖^2) ∧
      (∀ c : ℝ, 0 ≤ c → (∀ i, a i ≤ c) → ‖M‖^2 ≤ c) ∧
      tailTrace M k = ∑ i, (a i)^k := by
  obtain ⟨b,a,d,h⟩ := gram_diagonal (Y:=M)
  have u : ‖adjoint M*M‖ = ‖M‖^2 := (norm_adjoint_comp_self M).trans (sq _).symm
  refine ⟨a,h,fun i => (le_abs_self _).trans ((d.eval_le i).trans_eq u),?_,?_⟩
  · intro c p v
    exact u.symm.le.trans (diagonal_bound b b _ a d.eval p fun i => ⟨h i,v i⟩)
  have e (i : Fin (finrank ℝ E)) (l : ℕ) : ((adjoint M*M)^l) (b i) = (a i)^l • b i := by
    induction l with
    | zero => rw [pow_zero,pow_zero,one_smul];rfl
    | succ l ih =>
      rw [pow_succ,pow_succ]
      change ((adjoint M*M)^l) ((adjoint M*M) (b i)) = _
      rw [d.eval,map_smul,ih,smul_smul,mul_comm]
  rw [tailTrace,realTr_basis b]
  exact sum_congr rfl fun i _ => by
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]

theorem tail_trace_bounds (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ tailTrace M k ∧ tailTrace M k ≤ dR E * (‖M‖^2)^k := by
  obtain ⟨a,p,q,_,e⟩ := tail_trace_data M k
  rw [e]
  refine ⟨sum_nonneg fun i _ => pow_nonneg (p _) _,?_⟩
  exact (sum_le_sum fun i _ => pow_le_pow_left₀ (p i) (q i) k).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rfl)

theorem tail_trace_lower (p : 0 ≤ a) (q : a < ‖M‖) (k : ℕ) :
    (a^2)^k ≤ tailTrace M k := by
  obtain ⟨b,h,_,u,e⟩ := tail_trace_data M k
  have v : ∃ i, a^2 < b i := by
    by_contra! g
    exact (pow_lt_pow_left₀ q p (by decide : 2 ≠ 0)).not_ge (u _ (sq_nonneg _) g)
  obtain ⟨i,g⟩ := v
  rw [e]
  exact (pow_le_pow_left₀ (sq_nonneg _) g.le k).trans (single_le_sum
    (f:=fun i => (b i)^k) (fun i _ => pow_nonneg (h _) _) (mem_univ i))

end

/-! Degree and coefficient bounds for the spectral test on the first draw. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def cross (M : E →L[ℝ] E) (R S : Rot E) := M*op (R*S⁻¹)*M

def gauge (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) := tailTrace (cross M R S) k

omit [FiniteDimensional ℝ E] in
theorem cross_short (p : ‖M‖ ≤ 1) (R S : Rot E) : ‖cross M R S‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans
    ((pulse_norm_mul _ _).trans p))

theorem cross_test (p : ‖M‖ ≤ 1) (S : Rot E) :
    MatrixTest 1 (dR E^2) (fun R => cross M R S) := by
  have q := (norm_mul_le (op S⁻¹) M).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans p)
  have t := ((MatrixTest.fixed p).mul test_op).mul (MatrixTest.fixed q)
  simp only [cross,map_mul,← mul_assoc]
  simp only [← mul_assoc] at t
  exact t.weaken (by decide) (by ring_nf;exact le_rfl)

theorem gauge_test (p : ‖M‖ ≤ 1) (k : ℕ) (S : Rot E) :
    PolyTest (2*k) (dR E * (dR E)^(6*k)) (fun R => gauge M k R S) := by
  have h := cross_test p S
  have a := h.adj.mul h
  have b (l : ℕ) : MatrixTest (2*l) ((dR E)^(6*l))
      (fun R => (adjoint (cross M R S) * cross M R S)^l) := by
    induction l with
    | zero =>
      simp only [mul_zero,pow_zero]
      exact MatrixTest.fixed (opNorm_le_bound _ zero_le_one fun _ => by simp)
    | succ l ih =>
      simp only [pow_succ _ l]
      exact (ih.mul a).weaken (by omega) (by rw [Nat.mul_succ,pow_add];ring_nf;exact le_rfl)
  let e := stdOrthonormalBasis ℝ E
  have g := poly_sum (I:=Fin (finrank ℝ E)) univ fun i _ =>
    b k (e i) (e i) (e.orthonormal.1 i).le (e.orthonormal.1 i).le
  simp only [card_univ,Fintype.card_fin] at g
  simp_rw [gauge,tailTrace,realTr_basis e]
  exact g

end

/-! A positive weighted polynomial majorant for rare directional motion. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

def weightCost (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d^6*(d*d^(6*k)))
def weightBound (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d)
def charged (W : Rot E → Rot E → ℝ) (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) :=
  (10000:ℝ)^k*(W R S * gauge M k R S)

theorem charged_test (p : ‖M‖ ≤ 1) (k : ℕ)
    (f : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S)) (S : Rot E) :
    PolyTest (4+2*k) (weightCost (dR E) k) (fun R => charged W M k R S) := by
  have c := ((f S).mul (gauge_test p k S)).scale (10000^k)
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 10000^k)] at c
  exact c

theorem charged_pos (p : 0 ≤ W R₀ S₀) (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ charged W M k R₀ S₀ :=
  mul_nonneg (by positivity) (mul_nonneg p (tail_trace_bounds _ _).1)

theorem charged_pay (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : 1/100 < ‖cross M R₀ S₀‖) :
    W R₀ S₀ ≤ charged W M k R₀ S₀ := by
  unfold charged gauge
  rw [mul_left_comm]
  apply le_mul_of_one_le_right p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_trace_lower (by norm_num) v k)
    (by positivity : (0:ℝ) ≤ 10000^k))
  rw [← mul_pow]
  norm_num

theorem charged_bound (p : ‖M‖ ≤ 1) (m : W R₀ S₀ ≤ 4) (k : ℕ) :
    charged W M k R₀ S₀ ≤ weightBound (dR E) k := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul m (g.trans ?_)
    (tail_trace_bounds _ _).1 (by norm_num)) (by positivity)
  exact mul_le_of_le_one_right e (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (cross_short p _ _)))

end

/-! The spectral majorant absorbs a fixed fraction on the favorable event. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem charged_low (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : ‖cross M R₀ S₀‖ ≤ 1/1000)
    (d : 4*dR E ≤ 100^k) : charged W M k R₀ S₀ ≤ W R₀ S₀/4 := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  have q : gauge M k R₀ S₀ ≤ dR E*((1/1000)^2)^k :=
    g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) v 2) k) e)
  unfold charged
  rw [mul_left_comm,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ p
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 10000^k)).trans ?_
  rw [mul_left_comm,← mul_pow,show (10000:ℝ)*((1/1000)^2) = 100⁻¹ by norm_num,
    inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [d]

omit [FiniteDimensional ℝ E] in
theorem draw_weights (μ : Law E) (W : Rot E → Rot E → ℝ) :
    twoDraw μ W =
      ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2*W i.1.2 i.2.2 := by
  simp only [twoDraw,Law.mean,smul_eq_mul,Finset.sum_product,mul_assoc,Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
theorem weights_total (μ : Law E) :
    ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2 = 1 := by
  simp only [Finset.sum_product,← Finset.mul_sum,μ.total,mul_one]

omit [FiniteDimensional ℝ E] in
theorem shift_first (u : StableTest μ X k δ) (p : 0 ≤ δ) (m : n ≤ k)
    (W : Rot E → Rot E → ℝ) (w : ∀ S, PolyTest n a (fun R => W R S)) :
    |twoDraw μ W - twoDraw μ (fun R S => W (X*R) S)| ≤ a*δ := by
  rw [draws_comm,draws_comm μ (fun R S => W (X*R) S)]
  exact mean_atoms μ _ _ fun i _ => u.poly p m (w i.2)

end

/-! Compare a fourth degree test with its weighted spectral majorant before a shift. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

omit [FiniteDimensional ℝ E] in
theorem rare_bound (bad : I → Prop) [DecidablePred bad] (F G : I → ℝ)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (p : ∀ i ∈ s, 0 ≤ G i)
    (h : ∀ i ∈ s, ¬bad i → F i ≤ G i/4) (u : ∀ i ∈ s, F i ≤ a) :
    (∑ i ∈ s, w₀ i * F i) ≤ (∑ i ∈ s, w₀ i * G i)/4+(∑ i ∈ s with bad i, w₀ i)*a := by
  rw [Finset.sum_div,sum_filter,Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  split
  · exact (mul_le_mul_of_nonneg_left (u i hi) (w i hi)).trans
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg (w i hi) (p i hi)) (by norm_num)))
  next m =>
    rw [zero_mul,add_zero,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi m) (w i hi)

theorem draw_pay (μ : Law E) (M : E →L[ℝ] E) (k : ℕ) (p : ∀ R S, 0 ≤ W R S)
    (c : 0 ≤ a) (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms,
      ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ a) :
    twoDraw μ W ≤ a+twoDraw μ (charged W M k) := by
  rw [draw_weights,draw_weights]
  conv => rhs; lhs; rw [← one_mul a,← weights_total μ,Finset.sum_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨u,v⟩ := mem_product.mp hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (μ.pos _ u) (μ.pos _ v))
  rcases le_or_gt ‖cross M i.1.2 i.2.2‖ (1/100) with l | l
  · exact (h _ u _ v l).trans (le_add_of_nonneg_right (charged_pos (p _ _) _ _))
  exact (charged_pay (p _ _) k l).trans (le_add_of_nonneg_left c)

end

/-! One left shift makes the weighted spectral majorant small over a pair of independent draws. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem draw_shift (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (μ : Law E) (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4) (d : 4*dR E ≤ 100^k) :
    ∃ X, RotationPath D Q J K n X ∧
      twoDraw μ (fun R S => charged W M k (X*R) S) ≤
        twoDraw μ (fun R S => W (X*R) S)/4+exp (-(dR E/10^8))*weightBound (dR E) k := by
  let B (i : Mark E × Mark E) := i.1.2*i.2.2⁻¹
  let ht (i : Mark E × Mark E) := μ.mass i.1 * μ.mass i.2
  have pos (i) (u : i ∈ μ.atoms ×ˢ μ.atoms) : 0 ≤ ht i :=
    mul_nonneg (μ.pos _ (mem_product.mp u).1) (μ.pos _ (mem_product.mp u).2)
  obtain ⟨X,r,g⟩ := path.tail sc f dim half p h c B pos (weights_total μ)
  refine ⟨X,r,?_⟩
  rw [draw_weights,draw_weights]
  have u : 0 ≤ weightBound (dR E) k := by unfold weightBound dR;positivity
  refine (rare_bound (fun i : Mark E × Mark E => 1/1000 < ‖M*op (X*B i)*M‖) (fun i => charged W M k (X*i.1.2) i.2.2)
    (fun i => W (X*i.1.2) i.2.2) pos (fun _ _ => w _ _) ?_
    (fun _ _ => charged_bound p (b _ _) k)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right g u))
  intro i _ l
  apply charged_low (w _ _) k _ d
  rw [cross,mul_assoc X]
  exact le_of_not_gt l

end

/-! Transfer an estimate from all good pairs of words to the full average. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem draw_absorb (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (law : TravelLaw μ D Q J K l δ)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (d : 4*dR E ≤ 100^k) (o : 4+2*k ≤ l)
    (e₁ : 4*dR E^6*((n:ℝ)*δ) ≤ ε)
    (e₂ : weightCost (dR E) k*((n:ℝ)*δ) ≤ ε)
    (e₃ : exp (-(dR E/10^8))*weightBound (dR E) k ≤ ε) (ep : 0 ≤ ε)
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ ε) :
    twoDraw μ W ≤ 5*ε := by
  obtain ⟨X,r,g⟩ := draw_shift path sc f dim half p h c μ w b d
  have u : StableTest μ X l ((n:ℝ)*δ) := law.path r
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) law.pos
  have a := abs_le.mp ((shift_first u z (by omega) W v).trans e₁)
  have q := abs_le.mp ((shift_first u z o (charged W M k) (charged_test p k v)).trans e₂)
  linarith only [g,a.1,q.2,e₃,draw_pay μ M k w ep small,ep]

end

/-! The coefficient costs of the polynomial tests are negligible on the comparison scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem weight_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    4*(d:ℝ)^6 ≤ tower t 8 ∧ weightCost d (t^4) ≤ tower t 8 ∧
    weightBound d (t^4) ≤ tower t 8 ∧ 4*(d:ℝ) ≤ 100^(t^4) ∧ 4+2*t^4 ≤ t^10 := by
  have h : 6000001 ≤ t := by omega
  have c := dim_ceiling big dim
  let b := tower t 7
  have large : 10000 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have a : 4 ≤ tower t 3 := le_trans (by norm_num) large
  have u : tower t 3 ≤ b := tower_mono h (by decide)
  have e := a.trans u
  have r := c.trans u
  have f : 0 ≤ b := (tower_pos _ _).le
  have y : (tower t 3)^(t^4) = b := by
    unfold b tower
    rw [← pow_mul,← pow_add]
  have v := (pow_le_pow_left₀ (by norm_num) large (t^4)).trans_eq y
  have g := (pow_le_pow_left₀ (by positivity) c (t^4)).trans_eq y
  have funs : ∀ m : ℕ, m ≤ 16 → b^m ≤ tower t 8 :=
    fun m l => tower_raise h (by decide) (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (funs 7 (by decide))
    rw [pow_succ' b 6]
    gcongr
  · rw [weightCost,mul_comm 6,pow_mul]
    refine (mul_le_mul v (mul_le_mul (mul_le_mul e (pow_le_pow_left₀ (by positivity) r 6)
      (by positivity) f) (mul_le_mul r (pow_le_pow_left₀ (by positivity) g 6) (by positivity) f)
      (by positivity) (by positivity)) (by positivity) f).trans ?_
    exact le_trans (by ring_nf;exact le_rfl) (funs 15 (by decide))
  · unfold weightBound
    exact (mul_le_mul v (mul_le_mul e r (by positivity) f) (by positivity) f).trans
      ((by ring_nf;exact le_rfl : b*(b*b) ≤ b^3).trans (funs 3 (by decide)))
  · refine (mul_le_mul a c (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact (tower_raise h (by decide : 3 < 4) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 100) _)
  · have j := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 5 ≤ 10)
    have l : 4 ≤ t^4 := (by omega : 4 ≤ t).trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ' t 4] at j
    exact le_trans (by omega : _ ≤ 3*t^4) ((Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans j)

end

/-! Two error comparisons for all admissible lengths and ambient dimensions. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem travel_margin (big : 120000000 ≤ t) (le : n ≤ heightN t 26234603)
    (e : a ≤ tower t 8) :
    a*((n:ℝ)*(tower t 26235603)⁻¹) ≤ (tower t 26235270)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have l : (n:ℝ) ≤ tower t 26234603 := by rw [← height_cast];exact_mod_cast le
  have b : a*(n:ℝ) ≤ tower t 26235270 := by
    refine (mul_le_mul (e.trans (tower_mono h (by decide : 8 ≤ 26234603))) l
      (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact tower_raise h (by decide) (by omega)
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

theorem tail_margin (big : 120000000 ≤ t) (hi : t^70479000 < d)
    (e : a ≤ tower t 8) :
    exp (-((d:ℝ)/10^8))*a ≤ (tower t 26235270)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have x : 10^8 * t^26235603 ≤ d := by
    refine (Nat.mul_le_mul_right _ (by omega : 10^8 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hi.le
  have y : tower t 26235603 ≤ exp ((d:ℝ)/10^8) := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (t^26235603)).trans ?_
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast x
  rw [Real.exp_neg,mul_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (exp_pos _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (e.trans (tower_mono h (by decide : 8 ≤ 26235270)))
    (tower_pos _ _).le).trans ((sq _).symm.le.trans
      ((tower_raise h (by decide) (by omega)).trans y))

end

/-! One simultaneous residual projection for a fixed set of conjugators. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem tilt_window (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (D : Finset (Rot E)) (Q : Submodule ℝ E) :
    ∃ n ≤ heightN t 26234603, ∃ P, ProjectionPath D Q n P ∧
      Residual D Q P (tower t 26233937)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have c := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 26233937))
  have l : 1 < tower t 26233937 := lt_of_lt_of_le (by norm_num) (tower_big h _ (by decide))
  apply residual_path D Q (inv_nonneg.mpr (tower_pos _ _).le)
  rw [height_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right c (sq_nonneg _)) ?_
  rw [← pow_succ']
  exact (pow_lt_pow_right₀ l (by decide : 2+1 < 4)).trans_le
    (tower_raise h (by decide) (by omega))

def ThinInput (t : ℕ) (D : Finset (Rot E)) (Q : Submodule ℝ E) (M : E →L[ℝ] E) : Prop :=
  ‖M‖ ≤ 1 ∧ ‖vec M‖^2 ≤ dR E/10^20 ∧
  ∀ P : E →L[ℝ] E, ‖P‖ ≤ 1 → Residual D Q P (tower t 26233937)⁻¹ →
    ‖P*adjoint M‖ ≤ 1/100000

end

/-! The comparison estimate at the final word lengths. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem FieldDesign.weighted (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (l : TravelLaw μ D Q J K (t^10) (tower t 26235603)⁻¹)
    (input : ThinInput t D Q M)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 →
      W r.2 s.2 ≤ (tower t 26235270)⁻¹) :
    twoDraw μ W ≤ 5*(tower t 26235270)⁻¹ := by
  obtain ⟨n,le,P,path,res⟩ := tilt_window z.big z.dim D Q
  obtain ⟨e₁,e₂,e₃,d,o⟩ := weight_price z.big z.dim
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have r : dR E ≤ 2*dR Qᗮ := by
    have g := Q.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*finrank ℝ Qᗮ)
  exact draw_absorb path z.units m.field (by omega) r input.1 input.2.1
    (input.2.2 P path.contract res) l w b v d o
    (travel_margin z.big le e₁) (travel_margin z.big le e₂)
    (tail_margin z.big z.high e₃) (inv_nonneg.mpr (tower_pos _ _).le) small

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
