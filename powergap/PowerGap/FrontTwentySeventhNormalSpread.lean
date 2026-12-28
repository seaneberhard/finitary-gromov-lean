/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTravelEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Words built from conjugates of separated rotations and their inverses. -/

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

inductive NormalWord (A T : Finset (Rot E)) : ℕ → Rot E → Prop
  | one : NormalWord A T 0 1
  | letter {V Z : Rot E} (v : V ∈ A) (z : Z ∈ T) : NormalWord A T 1 (V*Z*V⁻¹)
  | mul {n k : ℕ} {X Y : Rot E} (x : NormalWord A T n X) (y : NormalWord A T k Y) :
      NormalWord A T (n+k) (X*Y)
  | inv {n : ℕ} {X : Rot E} (x : NormalWord A T n X) : NormalWord A T n X⁻¹

omit [FiniteDimensional ℝ E]

omit [DecidableEq (Rot E)] in
theorem NormalWord.conj (u : NormalWord A₁ T n X) (h : ∀ V ∈ A₁, Y*V ∈ A₂) :
    NormalWord A₂ T n (Y*X*Y⁻¹) := by
  induction u with
  | one => simpa using (NormalWord.one (A:=A₂) (T:=T))
  | letter v z =>
    simpa only [mul_inv_rev,mul_assoc] using NormalWord.letter (h _ v) z
  | mul _ _ a b =>
    simpa only [mul_assoc,inv_mul_cancel_left] using a.mul b
  | inv _ a =>
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using a.inv

omit [DecidableEq (Rot E)] in
theorem NormalWord.mono (u : NormalWord A₁ T n X) (h : A₁ ⊆ A₂) :
    NormalWord A₂ T n X := by
  simpa using u.conj (Y:=1) (A₂:=A₂) (fun V v => by rw [one_mul];exact h v)

omit [DecidableEq (Rot E)] in
theorem NormalWord.turn (u : NormalWord A₁ T n X) (v : NormalWord A₁ T n Y) :
    NormalWord A₁ T (4*n) (turnComm X Y) := by
  rw [show 4*n = n+n+n+n by omega]
  exact ((u.inv.mul v.inv).mul u).mul v

theorem NormalWord.mem (u : NormalWord (D^m) T n X) (sym : D⁻¹ = D)
    (sub : T ⊆ D^m) : X ∈ D^(n*(3*m)) := by
  induction u with
  | one => simp
  | letter v z =>
    rw [show 1*(3*m) = m+2*m by omega]
    exact inner_word sym v (sub z)
  | mul _ _ a b => rw [add_mul,pow_add];exact mul_mem_mul a b
  | inv _ a => exact word_inv sym a

end

/-! Two uses of the on-ball test for normal words. -/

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

theorem NormalWord.test (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : ∀ Z ∈ T, OnBall D L₁ δ ε Z) (len : L₂+2*m ≤ L₁) :
    OnBall D L₂ δ ((n:ℝ)*ε) X := by
  induction u with
  | one =>
    intro Y _ _
    simp [commError]
  | @letter V Z v z =>
    rw [Nat.cast_one,one_mul]
    have h := (w _ z).conj one sym (word_inv sym v) len
    rwa [inv_inv] at h
  | mul _ _ a b =>
    rw [Nat.cast_add,add_mul]
    exact a.mul b
  | inv _ a => exact a.inv

omit [FiniteDimensional ℝ E] in
theorem NormalWord.lift (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (h : Y ∈ D^k) (len : k+m ≤ l) :
    NormalWord (D^l) T n (Y*X*Y⁻¹) := by
  apply u.conj
  intro V v
  apply pow_subset_pow_right one len
  rw [pow_add]
  exact mul_mem_mul h v

omit [FiniteDimensional ℝ E] in
theorem NormalWord.back (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (h : Y ∈ D^k) (len : k+m ≤ l) :
    NormalWord (D^l) T n (Y⁻¹*X*Y) := by
  simpa only [inv_inv] using u.lift one (word_inv sym h) len

end

/-! Telescope the displacement of any vector close to every conjugate exceptional space. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem quiet_motion (q : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (h : ‖Qᗮ.starProjection v‖ ≤ a) : ‖Z v-v‖ ≤ b*‖v‖+2*a := by
  have k := (q _ (Q.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le v) p)
  have l := norm_sub_le (Z (Qᗮ.starProjection v)) (Qᗮ.starProjection v)
  rw [Z.norm_map] at l
  have e : Z v-v = (Z (Q.starProjection v)-Q.starProjection v) +
      (Z (Qᗮ.starProjection v)-Qᗮ.starProjection v) := by
    rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add k (l.trans (by linarith only [h])))

theorem NormalWord.action (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (h : ∀ V ∈ A₁, ‖Qᗮ.starProjection (V.symm v)‖ ≤ a) :
    ‖X v-v‖ ≤ (n:ℝ)*(b*‖v‖+2*a) := by
  induction u with
  | one => simp
  | @letter V Z l r =>
    rw [Nat.cast_one,one_mul]
    change ‖V (Z (V.symm v))-v‖ ≤ _
    rw [← V.symm.norm_map, map_sub,V.symm_apply_apply]
    simpa only [V.symm.norm_map] using quiet_motion (q Z r) p (h V l)
  | @mul i j Y Z _ _ r s =>
    change ‖Y (Z v)-v‖ ≤ _
    rw [Nat.cast_add,add_mul,add_comm ((i:ℝ)*_)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y v) _).trans (add_le_add ?_ r)
    rw [← map_sub,Y.norm_map]
    exact s
  | @inv i Y _ r =>
    change ‖Y.symm v-v‖ ≤ _
    rw [← Y.norm_map,map_sub,Y.apply_symm_apply,norm_sub_rev]
    exact r

end

/-! The residual condition for every sufficiently short normal word. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem NormalWord.residual (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (d : 0 ≤ a) (r : ‖P₀‖ ≤ 1) (w : Residual A₁ Q P₀ a) :
    ‖offset X * adjoint P₀‖ ≤ (n:ℝ)*(b+2*a) := by
  by_contra! l
  obtain ⟨v,m,g⟩ := unit_witness (by positivity) l
  have e (V : Rot E) (h : V ∈ A₁) :
      ‖Qᗮ.starProjection (V.symm (adjoint P₀ v))‖ ≤ a := by
    have s := ((adjoint.norm_map _).le.trans (w V h))
    rw [transpose_mul,adjoint_tilt] at s
    have i := ((tilted Qᗮ V*adjoint P₀).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) m).trans s)
    change ‖tilted Qᗮ V (adjoint P₀ v)‖ ≤ a at i
    rwa [tilted_apply,V.norm_map] at i
  refine g.not_ge ((u.action q p e).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right p ?_) le_rfl) (by positivity)))
  exact mesh_contract ((adjoint.norm_map _).le.trans r) m

def halfOffset (X : Rot E) := (1/2:ℝ) • offset X

omit [FiniteDimensional ℝ E] in
theorem offset_two (X : Rot E) : ‖offset X‖ ≤ 2 := by
  have a : ‖(1:E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun z => by simp
  exact (norm_sub_le (op X) 1).trans ((add_le_add (norm_op X) a).trans_eq (by norm_num))

theorem NormalWord.thin (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (r : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (cost : (n:ℝ)*(b+2*(tower t 26233937)⁻¹) ≤ 1/100000) :
    ThinInput t A₁ Q (halfOffset X) := by
  unfold ThinInput halfOffset
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [offset_two X]
  · rw [vec_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [r,sq_nonneg ‖vec (offset X)‖]
  intro P v w
  rw [← adjoint.norm_map,transpose_mul,adjoint_adjoint,smul_mul_assoc,norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith only [(u.residual q p (inv_nonneg.mpr (tower_pos _ _).le) v w).trans cost]

end

/-! On the good space the displacement in every unit direction is controlled by its mean square. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open Sketch.CutGram

omit [FiniteDimensional ℝ E] in
theorem scalar_one (J K : E →L[ℝ] E) : LineScalar J K 1 :=
  ⟨1,0,0,0,by simp⟩

omit [FiniteDimensional ℝ E] in
theorem offset_energy (X : Rot E) (v : E) :
    ‖offset X v‖^2 = 2*‖v‖^2-2*⟪op X v,v⟫ := by
  change ‖X v-v‖^2 = 2*‖v‖^2-2*⟪X v,v⟫
  rw [norm_sub_sq_real,X.norm_map]
  ring

theorem uniform_move (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    dR E*‖offset X x‖^2 ≤ 2*‖vec (offset X)‖^2+16*dR E*a := by
  obtain ⟨e,g,w⟩ := align Q
  have u : dR E ≤ 2*g.card := by
    have k := w.count
    have l := card_add_card_compl g
    rw [Fintype.card_fin] at l
    unfold dR
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*g.card)
  have j : ‖(1:E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun z => by simp
  have r : (g.card:ℝ)*(‖offset X x‖^2-16*a) ≤ ‖vec (offset X)‖^2 := by
    rw [vec_norm e,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ g) fun i _ _ => sq_nonneg _)
    apply sum_le_sum
    intro i hi
    have m := e.orthonormal.norm_eq_one i
    have b := (abs_le.mp (line_compare s f dim p c (scalar_one J K) j h (w.left i hi) n m)).1
    rw [offset_energy,offset_energy,n,m]
    change -(8*a) ≤ ⟪op X x,x⟫-⟪op X (e i),e i⟫ at b
    linarith only [b]
  rcases le_total (‖offset X x‖^2-16*a) 0 with v|v
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (dR_nonneg E) v,sq_nonneg ‖vec (offset X)‖]
  linarith only [r,mul_le_mul_of_nonneg_right u v]

end

/-! Control the good and mixed quadratic terms in a large singular direction. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem small_direction (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a)
    (gap : 4*‖vec (offset X)‖^2+32*dR E*a < dR E*‖offset X‖^2)
    (h : x ∈ Qᗮ) :
    2*‖offset X x‖^2 ≤ ‖offset X‖^2*‖x‖^2 := by
  by_cases z : x = 0
  · simp [z]
  have d := norm_pos_iff.mpr z
  have m : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ d.ne']
  have e := uniform_move s f dim half p c (Qᗮ.smul_mem _ h) m
  have g : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  apply le_of_mul_le_mul_left _ g
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow] at e
  have b := mul_le_mul_of_nonneg_right e (sq_nonneg ‖x‖)
  field_simp at b
  linarith only [b,mul_le_mul_of_nonneg_right gap.le (sq_nonneg ‖x‖)]

theorem mixed_direction (s : ScalarList J K) (f : forbidden J K Q = Q)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (adjoint (op X)) a)
    (h : x ∈ Qᗮ) (k : y ∈ Q) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ⟪offset X y,offset X x⟫ ≤ 8*a := by
  have r := field_free (Q:=Q) s (x:=x) (by rwa [f])
  have t : y ∈ (fieldLine J K x)ᗮ := orthogonal_le r (by rwa [orthogonal_orthogonal])
  have b := (abs_le.mp (off_bound p c r t (u.trans (by norm_num)) (v.trans (by norm_num)))).1
  have d := (abs_le.mp (off_bound p w r t (u.trans (by norm_num)) (v.trans (by norm_num)))).1
  rw [adjoint_inner_left,real_inner_comm] at d
  have z : ⟪y,x⟫ = 0 := (mem_orthogonal _ _).mp h y k
  change ⟪X y-y,X x-x⟫ ≤ _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,X.inner_map_map,z,real_inner_comm (X x) y]
  change -(4*a) ≤ ⟪X x,y⟫ at b
  change -(4*a) ≤ ⟪X y,x⟫ at d
  linarith only [b,d]

end

/-! A maximum displacement direction and its behavior under conjugation. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

def PeakMotion (X : Rot E) (v : E) :=
  ‖v‖ = 1 ∧ ∀ y : E, ⟪offset X v,offset X y⟫ = ‖offset X‖^2*⟪v,y⟫

theorem peak_motion (X : Rot E) (h : 0 < finrank ℝ E) : ∃ v, PeakMotion X v := by
  obtain ⟨b,a,d,p⟩ := gram_diagonal (Y:=offset X)
  obtain ⟨i,_,g⟩ := exists_max_image univ a ⟨⟨0,h⟩,mem_univ _⟩
  have l : a i = ‖offset X‖^2 := by
    rw [← norm_gram]
    exact le_antisymm ((le_abs_self _).trans (d.eval_le _))
      (diagonal_bound b b _ a d.eval (p i) fun j => ⟨p j,g j (mem_univ _)⟩)
  refine ⟨b i,b.orthonormal.norm_eq_one i,?_⟩
  intro y
  rw [← adjoint_inner_left]
  change ⟪(adjoint (offset X)*offset X) (b i),y⟫ = _
  rw [d.eval,l,real_inner_smul_left]

omit [FiniteDimensional ℝ E]

theorem PeakMotion.attain (h : PeakMotion X v) : ‖offset X v‖ = ‖offset X‖ := by
  have d := h.2 v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.1,one_pow,mul_one] at d
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp d

theorem offset_back (Y X : Rot E) (v : E) :
    Y (offset (Y⁻¹*X*Y) v) = offset X (Y v) := by
  change Y (Y.symm (X (Y v))-v) = X (Y v)-Y v
  rw [map_sub,Y.apply_symm_apply]

theorem PeakMotion.back (h : PeakMotion X v) (Y : Rot E) :
    PeakMotion (Y⁻¹*X*Y) (Y.symm v) := by
  refine ⟨(Y.symm.norm_map _).trans h.1,fun y => ?_⟩
  rw [← Y.inner_map_map,offset_back,offset_back,Y.apply_symm_apply,h.2,shifted_size,
    ← Y.inner_map_map (Y.symm v) y,Y.apply_symm_apply]

end

/-! A large singular direction is close to the exceptional space when the energy is too small. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem back_hs (Y : Rot E) (M : E →L[ℝ] E) : ‖vec (back Y M)‖ = ‖vec M‖ := by
  refine le_antisymm ?_ ?_
  · unfold back
    exact (vec_right_contraction _ (norm_op _)).trans
      (vec_left_contraction ((adjoint.norm_map _).le.trans (norm_op _)) _)
  have e : back Y⁻¹ (back Y M) = M := by
    rw [← back_chain,mul_inv_cancel,back,map_one,adjoint_one,one_mul,mul_one]
  have d : ‖vec (back Y⁻¹ (back Y M))‖ ≤ ‖vec (back Y M)‖ :=
    (vec_right_contraction _ (norm_op _)).trans
      (vec_left_contraction ((adjoint.norm_map _).le.trans (norm_op _)) _)
  rwa [e] at d

theorem offset_hs (Y X : Rot E) :
    ‖vec (offset (Y⁻¹*X*Y))‖ = ‖vec (offset X)‖ := by
  rw [offset,shift_back,back_hs]
  rfl

theorem PeakMotion.project (e : PeakMotion X v)
    (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (adjoint (op X)) a)
    (gap : 4*‖vec (offset X)‖^2+32*dR E*a < dR E*‖offset X‖^2) :
    ‖Qᗮ.starProjection (‖offset X‖ • v)‖^2 ≤ 16*a := by
  let x := Qᗮ.starProjection v
  let y := Q.starProjection v
  have hx : x ∈ Qᗮ := Qᗮ.starProjection_apply_mem _
  have hy : y ∈ Q := Q.starProjection_apply_mem _
  have l := small_direction s f dim half p c gap hx
  have b := mixed_direction s f p c w hx hy
    ((Qᗮ.norm_starProjection_apply_le v).trans_eq e.1) ((Q.norm_starProjection_apply_le v).trans_eq e.1)
  have t : ⟪v,x⟫ = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq (x:=x)]
    exact (congrArg (fun u => ⟪v,u⟫) (starProjection_eq_self_iff.mpr hx)).symm.trans
      (inner_starProjection_left_eq_right Qᗮ v x).symm
  have r := e.2 x
  have id : y+x = v := starProjection_add_starProjection_orthogonal v
  rw [t] at r
  rw [show offset X v = offset X y + offset X x by rw [← map_add,id]] at r
  rw [inner_add_left,real_inner_self_eq_norm_sq] at r
  rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow]
  change ‖offset X‖^2*‖x‖^2 ≤ _
  linarith only [r,l,b]

end

/-! Operator displacement is controlled by normalized energy, without an invariant splitting. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

def EnergyBound (X : Rot E) (ε : ℝ) :=
  dR E*‖offset X‖^2 ≤ 4*‖vec (offset X)‖^2+dR E*ε

theorem NormalWord.spread (u : NormalWord A₁ T n X)
    (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (c : 0 ≤ a) (l : 0 ≤ ρ) (sq₀ : 16*a ≤ ρ^2)
    (g : ∀ V ∈ A₁, GoodColumns J K Q (op (V⁻¹*X*V)) a ∧
      GoodColumns J K Q (adjoint (op (V⁻¹*X*V))) a)
    (margin : 32*a ≤ ε) (cost : (n:ℝ)*(b*2+2*ρ) ≤ ε) :
    EnergyBound X ε := by
  unfold EnergyBound
  rcases le_or_gt (dR E*‖offset X‖^2) (4*‖vec (offset X)‖^2+32*dR E*a) with h|h
  · linarith only [h,mul_le_mul_of_nonneg_left margin (dR_nonneg E)]
  obtain ⟨v,e⟩ := peak_motion X (by omega)
  have w (V : Rot E) (i : V ∈ A₁) : ‖Qᗮ.starProjection (V.symm (‖offset X‖ • v))‖ ≤ ρ := by
    have b := (e.back V).project s f dim half c (g V i).1 (g V i).2
      (by rwa [offset_hs,shifted_size])
    rw [shifted_size] at b
    rw [map_smul]
    exact le_of_sq_le_sq (b.trans sq₀) l
  have r := u.action q p w
  change ‖offset X (‖offset X‖ • v)‖ ≤ _ at r
  rw [map_smul,norm_smul,norm_smul,e.1,mul_one,e.attain,
    Real.norm_of_nonneg (norm_nonneg _),← sq] at r
  have t := r.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (offset_two X) p) le_rfl) (by positivity)).trans cost)
  exact (mul_le_mul_of_nonneg_left t (dR_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
