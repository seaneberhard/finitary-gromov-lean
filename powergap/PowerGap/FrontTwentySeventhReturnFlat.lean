/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhExternalEnd
public import PowerGap.PowerPhase

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Powers in the scalar algebra. -/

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

omit [FiniteDimensional ℝ E] in
theorem LineScalar.plus (u : LineScalar J K M) (v : LineScalar J K N) :
    LineScalar J K (M+N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,h,rfl⟩ := v
  exact ⟨a+e,b+f,c+g,d+h,by simp only [add_smul]; abel⟩

omit [FiniteDimensional ℝ E] in
theorem LineScalar.scale (u : LineScalar J K M) (x : ℝ) : LineScalar J K (x • M) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  exact ⟨x*a,x*b,x*c,x*d,by simp only [smul_add,mul_smul]⟩

theorem LineScalar.spin (u : LineScalar J K M) (s : ScalarList J K) :
    LineScalar J K (J*M) ∧ LineScalar J K (K*M) := by
  have f {A : E →L[ℝ] E} (h : A=0 ∨ Imaginary A) : ∃ b : ℝ, A*A=b • (1:E →L[ℝ] E) := by
    rcases h with rfl|g
    · exact ⟨0,by simp⟩
    exact ⟨-1,by rw [g.square,neg_one_smul]⟩
  obtain ⟨j,w⟩ := f (scalar_cases s).1
  obtain ⟨k,v⟩ := f (scalar_cases s).2.1
  have g := (field_skew s).2.2.2
  obtain ⟨a,b,c,d,rfl⟩ := u
  constructor
  · refine ⟨b*j,a,d*j,c,?_⟩
    simp only [mul_add,mul_smul_comm,mul_one,← mul_assoc J J K,w,smul_mul_assoc,one_mul,
      smul_smul]
    abel
  · refine ⟨c*k,-(d*k),a,-b,?_⟩
    have e : K*(J*K)=-(k • J) := by rw [← mul_assoc,g,neg_mul,mul_assoc,v,mul_smul_comm,mul_one]
    simp only [mul_add,mul_smul_comm,mul_one,e,g,v,smul_neg,neg_smul,smul_smul]
    abel

theorem LineScalar.times (u : LineScalar J K M) (v : LineScalar J K N)
    (s : ScalarList J K) : LineScalar J K (M*N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨l,r⟩ := v.spin s
  simp only [add_mul,smul_mul_assoc,one_mul,mul_assoc J K N]
  exact (((v.scale a).plus (l.scale b)).plus (r.scale c)).plus (((r.spin s).1).scale d)

theorem LineScalar.power (u : LineScalar J K M) (s : ScalarList J K) (j : ℕ) :
    LineScalar J K (M^j) := by
  induction j with
  | zero => exact ⟨1,0,0,0,by simp⟩
  | succ j ih => rw [pow_succ]; exact ih.times u s

end

/-! Orthogonality to scalar matrices over the full field. -/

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

theorem LineScalar.blank (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*M=M*J) (e : ctau J M=0) : ⟪frame N,frame M⟫=0 := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  rw [ctau_re,Complex.zero_re] at a
  rw [ctau_im,Complex.zero_im] at b
  obtain ⟨j,k,g,h⟩ := field_skew s
  have r : tau (adjoint K*M) = 0 ∧ tau (adjoint (J*K)*M) = 0 := by
    rcases s with ⟨rfl,rfl⟩|⟨_,rfl⟩|⟨l,_,_⟩
    · simp
    · simp
    have f : (J*K)*J = -(J*(J*K)) := by rw [mul_assoc,h,mul_neg]
    rw [k,g,neg_mul,neg_mul,map_neg,map_neg,tau_invisible l h c,tau_invisible l f c,neg_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨u,v,w,m,rfl⟩ := u
  rw [frame_inner]
  simp only [map_add,map_smul,adjoint_one,add_mul,smul_mul_assoc,one_mul,a,b,r.1,r.2,
    smul_zero,add_zero]

theorem deviation_zero [Nontrivial E] (s : ScalarList J K) :
    ctau J (deviation J X)=0 := by
  have e := ctau_scale_product s (op X) 1
  rw [ctau_one (field_skew s).1,mul_one,mul_one] at e
  rw [deviation,ctau_sub,e,sub_self]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.of_complex (J K : E →L[ℝ] E) (u : ℂ) :
    LineScalar J K (scaleMatrix J u) := ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

end

/-! Converting scalar distance to a lower bound on bias. -/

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

theorem return_distance [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*op X=op X*J) :
    1-bias J X ≤ ‖frame (op X-N)‖^2 := by
  let R := scaleMatrix J (ctau J (op X))
  have n : LineScalar J K (N-R) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      u.plus ((LineScalar.of_complex J K (ctau J (op X))).scale (-1))
  have j : J*deviation J X=deviation J X*J := by
    have h : J*R=R*J := by
      simp only [R,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
    rw [deviation,mul_sub,sub_mul,c,h]
  have o := LineScalar.blank s n j (deviation_zero s)
  have d : op X-N=deviation J X-(N-R) := by unfold deviation R; abel
  rw [d,frame_sub,norm_sub_sq_real,real_inner_comm (frame (N-R)),o,deviation_square s]
  have q : bias J X ≤ 1 := rotTrace_bound s X
  have p : 0 ≤ bias J X := norm_nonneg _
  nlinarith only [mul_nonneg p (sub_nonneg.mpr q),sq_nonneg ‖frame (N-R)‖]

end

/-! Following the powers on a fixed summand and paying the complementary rank once. -/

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

omit [FiniteDimensional ℝ E] in
theorem contract_powers [Nontrivial E] (u : ‖N‖ ≤ 1) (i : ℕ) : ‖N^i‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) u)

theorem powers_near [Nontrivial E] (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖(op (X^i)-N^i)*P.starProjection‖ ≤ (i:ℝ)*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    have f : Commute P.starProjection N := j
    have h : (op (X^(i+1))-N^(i+1))*P.starProjection =
        op X*((op (X^i)-N^i)*P.starProjection)+(op X-N)*P.starProjection*N^i := by
      rw [pow_succ',pow_succ',map_mul op, mul_assoc (op X-N),(f.pow_right i).eq,
        ← mul_assoc,← mul_assoc,← add_mul,mul_sub,sub_mul (op X) N]
      abel
    rw [h,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op X)).trans ih)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract_powers u i)).trans b)

theorem powers_frame [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) (tp : 0 < t)
    (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖frame (op (X^i)-N^i)‖^2 ≤ 2*((i:ℝ)*ε) + ((t:ℝ)^70000)⁻¹*4 := by
  let A := op (X^i)-N^i
  have h : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (contract_powers u _)).trans_eq (by norm_num))
  have r : ‖adjoint A‖ ≤ 2 := (adjoint.norm_map _).le.trans h
  have x : ‖adjoint A*A*P.starProjection‖ ≤ 2*((i:ℝ)*ε) := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul r (powers_near u j b i) (norm_nonneg _) (by norm_num))
  have v : ‖adjoint A*A‖ ≤ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul r h (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rw [frame_square]
  exact (le_abs_self _).trans ((trace_near g tp x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity))))

end

/-! Range of the scalar approximation after taking powers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem return_price (big : 120000000 ≤ t) (l : n ≤ heightN t 25488000) :
    2*((n:ℝ)*(tower t 26198770)⁻¹)+((t:ℝ)^70000)⁻¹*4 ≤ (invPower t 32400)^2 := by
  have h : 6000001 ≤ t := by omega
  have q : (n:ℝ) ≤ tower t 25488000 := by rw [← height_cast]; exact_mod_cast l
  have a := (inv_fee big (by decide : 25488000 < 26198770) q).trans
    (inv_step big (by decide : 20000 ≤ 25488000))
  have e := (energy_noise big).1.trans (invPower_mono h (by decide : 70000 ≤ 100000000))
  have f := invPower_gain h (by decide : 32400+32400 < 70000)
    (by norm_num : (6:ℝ) ≤ 6000001)
  have w : ((t:ℝ)^70000)⁻¹ = invPower t 70000 := by rw [invPower,power,Nat.cast_pow]
  rw [w,sq,invPower_mul]
  linarith only [e,a,f,invPower_pos h 70000]

end

/-! A high bias return is flat throughout the screen for orders. -/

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

theorem Platform.flat (v : Platform (relatives s B) T t n
      (reachField η (tower t 26268770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26268770)) l)
    (hl : l ≤ heightN t 26227937) (b : 1-bias J X ≤ 1/10^28) :
    FlatPowers J X (heightN t 25488000) (invPower t 32400) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have h : ‖frame (deviation J X)‖ ≤ 1/10^12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [deviation_square z.units]
    nlinarith only [b,sq_nonneg (bias J X-1)]
  have k : heightN t 80000*n ≤ heightN t 26227937 := by
    exact (Nat.mul_le_mul_right n (height_le z.big (by decide : 80000 ≤ 240000))).trans
      (v.1.span.trans (height_le z.big (by decide)))
  obtain ⟨N,L,u,j,g⟩ := v.2.1.approx m z x hl v.1.pos k (LineScalar.of_complex _ _ _) h
  have c : Commute J (op X) := word_central z.left (in_range.mp x).1
  intro i hi
  have d : J*op (X^i)=op (X^i)*J := by rw [map_pow];exact (c.pow_right _).eq
  exact (return_distance z.units (L.power z.units i) d).trans
    ((powers_frame v.2.1.rk (by have := z.big;omega) u j g i).trans (return_price z.big hi))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
