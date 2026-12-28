/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSignSpace

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Finite subgaussian averages on every orbit in the good space. -/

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

theorem shift_average {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → I → ℝ) (p : 0 ≤ a)
    (u : ∀ w, b ≤ a * ∑ i ∈ s, f w i)
    (v : ∀ i ∈ s, ∑ w, f w i ≤ (Fintype.card Ω:ℝ)*δ) :
    b ≤ (s.card:ℝ)*(a*δ) := by
  have q : (0:ℝ) < Fintype.card Ω := by positivity
  apply le_of_mul_le_mul_left _ q
  calc
    _ = ∑ _w : Ω, b := by simp
    _ ≤ ∑ w, a * ∑ i ∈ s, f w i := sum_le_sum fun w _ => u w
    _ = a * ∑ i ∈ s, ∑ w, f w i := by rw [← Finset.mul_sum,sum_comm]
    _ ≤ a * ∑ _i ∈ s, (Fintype.card Ω:ℝ)*δ :=
      mul_le_mul_of_nonneg_left (sum_le_sum v) p
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

def SphereAverage (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a ρ : ℝ)
    (T : Finset (Rot E)) : Prop :=
  T.Nonempty ∧ (∀ U ∈ T, Admissible Q J K U) ∧
    ∀ x ∈ Qᗮ, ∀ y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ U ∈ T, exp (a*⟪x,U y⟫)) ≤
        (T.card:ℝ)*exp (a*ρ + a^2*‖x‖^2/(finrank ℝ Qᗮ:ℝ))

theorem sphere_average (v : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (p : 0 ≤ a) (r : 0 < ρ) :
    ∃ T, SphereAverage Q J K a ρ T := by
  obtain ⟨T,g,q,l⟩ := finite_rotations Q J K a r
  rw [abs_of_nonneg p] at l
  refine ⟨T,g,q,?_⟩
  intro x h y u w
  have d := Q.finrank_add_finrank_orthogonal
  obtain ⟨z,e,j⟩ := sign_space Qᗮ (by omega) x a
  rw [Real.exp_add]
  refine shift_average (fun i U => exp (a*⟪z i,U y⟫)) (exp_pos _).le ?_ ?_
  · intro i
    obtain ⟨V,k,b⟩ := good_transitive v f dim h (e i).1 (e i).2.symm
    simpa only [b] using l V k x y u w
  intro U _
  exact j (U y) (by rwa [U.norm_map])

end

/-! Splitting off the deterministic component of a conjugated rotation. -/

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

theorem tilt_coordinate (h : Admissible Q J K X) (x y : E) :
    ⟪x,X y⟫ = ⟪Q.starProjection x,y⟫+⟪Qᗮ.starProjection x,X y⟫ := by
  have w : ⟪Q.starProjection x,X y⟫ = ⟪Q.starProjection x,y⟫ := by
    conv => rhs; rw [← X.inner_map_map,h.fix _ (Q.starProjection_apply_mem _)]
  rw [← w,← inner_add_left,starProjection_add_starProjection_orthogonal]

theorem tilt_test (V : Rot E) (h : Admissible Q J K X) (x y : E) :
    ⟪x,(V*X*V⁻¹) y⟫ =
      ⟪tilted Q V x,y⟫+⟪Qᗮ.starProjection (V.symm x),X (V.symm y)⟫ := by
  change ⟪x,V (X (V.symm y))⟫ = _
  rw [← V.symm.inner_map_map x,V.symm_apply_apply,tilt_coordinate h,tilted_apply,
    ← V.symm.inner_map_map (V _),V.symm_apply_apply]

theorem tilt_energy (Q : Submodule ℝ E) (V : Rot E) (x : E) :
    ‖Qᗮ.starProjection (V.symm x)‖^2 = ‖x‖^2-‖tilted Q V x‖^2 := by
  have g := norm_sq_eq_add_norm_sq_starProjection (V.symm x) Q
  rw [V.symm.norm_map] at g
  rw [tilted_apply,V.norm_map]
  linarith only [g]

theorem tilt_short (Q : Submodule ℝ E) (V : Rot E) (x : E) :
    ‖tilted Q V x‖ ≤ ‖x‖ :=
  ((tilted Q V).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (tilted_bound _ _))

end

/-! A single random conjugate, charged exactly to the decrease in squared length. -/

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

theorem SphereAverage.tilt (h : SphereAverage Q J K a ρ T)
    (V : Rot E) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    (∑ X ∈ T, exp (a*⟪x,(V*X*V⁻¹) y⟫)) ≤
      (T.card:ℝ)*exp (a*ρ + a*⟪tilted Q V x,y⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖tilted Q V x‖^2)) := by
  have n : ‖Qᗮ.starProjection (V.symm x)‖ ≤ 1 :=
    (Qᗮ.norm_starProjection_apply_le _).trans ((V.symm.norm_map _).le.trans p)
  have m := h.2.2 _ (Qᗮ.starProjection_apply_mem _) (V.symm y) n ((V.symm.norm_map _).le.trans q)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left m (exp_pos (a*⟪tilted Q V x,y⟫)).le).trans ?_)
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro X e
    rw [tilt_test V (h.2.1 X e),mul_add,Real.exp_add]
  rw [mul_left_comm,← Real.exp_add,tilt_energy]
  apply le_of_eq
  congr 2
  ring

end

/-! One choice of rotation controls any prescribed finite positive sum. -/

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

theorem some_weighted {Ω : Type} {U : Finset Ω} (ne : U.Nonempty) (h : Ω → I → ℝ)
    (c : I → ℝ) (p : ∀ i ∈ s, 0 ≤ w₀ i)
    (v : ∀ i ∈ s, ∑ j ∈ U, h j i ≤ (U.card:ℝ)*c i) :
    ∃ j ∈ U, ∑ i ∈ s, w₀ i*h j i ≤ ∑ i ∈ s, w₀ i*c i := by
  by_contra! z
  have l := Finset.sum_lt_sum_of_nonempty ne z
  rw [sum_const,nsmul_eq_mul,sum_comm,Finset.mul_sum] at l
  apply l.not_ge
  apply sum_le_sum
  intro i m
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (v i m) (p i m)

theorem SphereAverage.select (h : SphereAverage Q J K a ρ T)
    (V : Rot E) (p : ∀ i ∈ s, ‖f i‖ ≤ 1) (q : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (u : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ X, Admissible Q J K X ∧
      (∑ i ∈ s, w₀ i * exp (a*⟪f i,(V*X*V⁻¹) (g i)⟫)) ≤
      ∑ i ∈ s, w₀ i * exp (a*ρ + a*⟪tilted Q V (f i),g i⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖f i‖^2-‖tilted Q V (f i)‖^2)) := by
  obtain ⟨X,m,k⟩ := some_weighted h.1 (fun X i => exp (a*⟪f i,(V*X*V⁻¹) (g i)⟫))
    _ u (fun i j => h.tilt V (p i j) (q i j))
  exact ⟨X,h.2.1 _ m,k⟩

end

/-! A product of residual projections and a corresponding sequence of admissible rotations. -/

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

inductive ProjectionPath (D : Finset (Rot E)) (Q : Submodule ℝ E) :
    ℕ → (E →L[ℝ] E) → Prop
  | start : ProjectionPath D Q 0 1
  | step {V : Rot E} {n : ℕ} {A : E →L[ℝ] E} (v : V ∈ D) (w : ProjectionPath D Q n A) :
      ProjectionPath D Q (n+1) (A * tilted Q V)

inductive RotationPath (D : Finset (Rot E)) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) :
    ℕ → Rot E → Prop
  | start : RotationPath D Q J K 0 1
  | step {V : Rot E} {n : ℕ} {U X : Rot E} (v : V ∈ D) (r : Admissible Q J K X)
      (w : RotationPath D Q J K n U) :
      RotationPath D Q J K (n+1) (V*X*V⁻¹ * U)

theorem ProjectionPath.contract (u : ProjectionPath D Q n P₀) : ‖P₀‖ ≤ 1 := by
  induction u with
  | start => exact opNorm_le_bound _ zero_le_one fun z => by simp
  | @step V n A v w ih =>
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (tilted_bound _ _)).trans ih)

theorem ProjectionPath.short (u : ProjectionPath D Q n P₀) (x : E) : ‖P₀ x‖ ≤ ‖x‖ :=
  (P₀.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) u.contract)

end

/-! A deterministic choice of all rotations with telescoping variance cost. -/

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

theorem ProjectionPath.average (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K a ρ T)
    (p : ∀ i ∈ s, ‖f i‖ ≤ 1) (q : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (a*⟪f i,U (g i)⟫)) ≤
      ∑ i ∈ s, w₀ i * exp (n*(a*ρ) + a*⟪P₀ (f i),g i⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖f i‖^2-‖P₀ (f i)‖^2)) := by
  induction u generalizing f w₀ with
  | start =>
    refine ⟨_,.start,?_⟩
    simp only [Nat.cast_zero,zero_mul,zero_add,show ∀ x : E, (1 : E →L[ℝ] E) x = x from fun _ => rfl,
      sub_self,mul_zero,add_zero]
    exact le_rfl
  | @step V n A v u ih =>
    let B := tilted Q V
    let c := a^2/(finrank ℝ Qᗮ:ℝ)
    let b i := a*ρ + c*(‖f i‖^2-‖B (f i)‖^2)
    let wt i := w₀ i*exp (b i)
    have k : ∀ i ∈ s, ‖B (f i)‖ ≤ 1 := fun i m => (tilt_short _ _ _).trans (p i m)
    have l : ∀ i ∈ s, 0 ≤ wt i := fun i m => mul_nonneg (w i m) (exp_pos _).le
    obtain ⟨U,d,e⟩ := ih k l
    have r : ∀ i ∈ s, ‖U (g i)‖ ≤ 1 := fun i m => (U.norm_map _).le.trans (q i m)
    obtain ⟨X,j,t⟩ := h.select V p r w
    refine ⟨_,.step v j d,t.trans (le_trans ?_ (e.trans ?_))⟩
    · apply sum_le_sum
      intro i _
      unfold wt b c B
      rw [mul_assoc,← Real.exp_add]
      apply le_of_eq
      congr 2
      ring
    apply sum_le_sum
    intro i _
    unfold wt b c B
    rw [mul_assoc,← Real.exp_add,show (A*tilted Q V) (f i) = A (tilted Q V (f i)) from rfl,Nat.cast_succ]
    apply le_of_eq
    congr 2
    ring

end

/-! A new residual projection pays for its effect by the loss of Hilbert–Schmidt energy. -/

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

theorem adjoint_tilt (Q : Submodule ℝ E) (V : Rot E) :
    adjoint (tilted Q V) = tilted Q V := by
  rw [tilted,transpose_mul,transpose_mul,proj_adj,reverse_adj,reverse_adj,inv_inv,mul_assoc]

theorem split_tilt (Q : Submodule ℝ E) (V : Rot E) :
    tilted Q V + tilted Qᗮ V = 1 := by
  ext x
  rw [add_apply,tilted_apply,tilted_apply,← map_add,starProjection_add_starProjection_orthogonal,
    V.apply_symm_apply]
  rfl

theorem path_energy (Q : Submodule ℝ E) (M : E →L[ℝ] E) (V : Rot E) :
    ‖vec (M * tilted Q V)‖^2 + ‖vec (M * tilted Qᗮ V)‖^2 = ‖vec M‖^2 := by
  rw [← vec_adjoint (M * tilted Q V),← vec_adjoint (M * tilted Qᗮ V),
    transpose_mul,transpose_mul,adjoint_tilt,adjoint_tilt,
    ← tilted_test,← tilted_test,← inner_add_right (𝕜:=ℝ) (vec (adjoint M)),← vec_add,← add_mul,
    split_tilt,one_mul,real_inner_self_eq_norm_sq,vec_adjoint]

end

/-! An ordered product of projections whose range is almost in every exceptional subspace after taking the adjoint. -/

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

def Residual (D : Finset (Rot E)) (Q : Submodule ℝ E) (P : E →L[ℝ] E) (ε : ℝ) :=
  ∀ V ∈ D, ‖P*tilted Qᗮ V‖ ≤ ε

theorem residual_path (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (p : 0 ≤ δ) (k : ℕ) (cost : dR E < (k:ℝ)*δ^2) :
    ∃ n ≤ k, ∃ M, ProjectionPath D Q n M ∧ Residual D Q M δ := by
  by_contra! h
  have c (j : ℕ) (hj : j ≤ k) :
      ∃ M, ProjectionPath D Q j M ∧ ‖vec M‖^2+(j:ℝ)*δ^2 ≤ dR E := by
    induction j with
    | zero =>
      refine ⟨_,.start,?_⟩
      rw [vec_square,adjoint_one,mul_one,realTr_one,Nat.cast_zero,zero_mul,add_zero]
    | succ j ih =>
      obtain ⟨M,u,v⟩ := ih (by omega)
      have r := h j (by omega) M u
      unfold Residual at r
      push Not at r
      obtain ⟨V,a,b⟩ := r
      have l := pow_le_pow_left₀ p (b.le.trans (norm_lt_vec _)) 2
      refine ⟨_,.step a u,?_⟩
      rw [Nat.cast_succ]
      linarith only [v,l,path_energy Q M V]
  obtain ⟨M,_,a⟩ := c k le_rfl
  exact cost.not_ge ((le_add_of_nonneg_left (sq_nonneg _)).trans a)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
