/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhQuietStep

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Norm identities for the reversed group commutator. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

def turnComm (X Y : Rot E) := X⁻¹*(Y⁻¹*X*Y)

theorem turn_norm (X Y : Rot E) :
    ‖offset (turnComm X Y)‖ = commError (op X) Y := by
  rw [turnComm,relative_norm,commError,← op_left Y,mul_sub,← map_mul,← map_mul,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul]

theorem error_reversed (X Y : Rot E) :
    commError (op X) Y = commError (op Y) X := norm_sub_rev _ _

theorem turn_first (X Y : Rot E) : ‖offset (turnComm X Y)‖ ≤ 2*‖offset X‖ := by
  have id : op X*op Y-op Y*op X = offset X*op Y-op Y*offset X := by
    rw [offset,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right]
  rw [turn_norm,commError,id,two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [op_left,op_right])

theorem turn_pair (X Y : Rot E) :
    ‖offset (turnComm X Y)‖ ≤ 2*‖offset X‖*‖offset Y‖ := by
  have id : op X*op Y-op Y*op X = offset X*offset Y-offset Y*offset X := by
    rw [offset,offset,sub_mul,mul_sub,one_mul,mul_one,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [turn_norm,commError,id,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  exact (norm_mul_le _ _).trans_eq (mul_comm _ _)

end

/-! Positivity of the trace pairing with a word in an operator ball. -/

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

omit [FiniteDimensional ℝ E] in
theorem near_positive (s : ‖offset X‖ ≤ 1/2) (v : E) :
    ‖v‖^2 ≤ 2*⟪op X v,v⟫ := by
  have h := (abs_real_inner_le_norm (offset X v) v).trans (mul_le_mul_of_nonneg_right
    (((offset X).le_opNorm v).trans (mul_le_mul_of_nonneg_right s (norm_nonneg _)))
    (norm_nonneg _))
  rw [offset,sub_apply,show (1:E →L[ℝ] E) v = v by rfl,inner_sub_left,real_inner_self_eq_norm_sq,abs_le] at h
  linarith only [h.1]

theorem turn_lower (s : ‖offset X‖ ≤ 1/2) (M : E →L[ℝ] E) :
    ‖M‖^2 ≤ 2*realTr (adjoint M*(op X*M)) := by
  let e := stdOrthonormalBasis ℝ E
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec M) 2).trans ?_
  rw [vec_norm e,realTr_basis e,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  change _ ≤ 2*⟪(adjoint M) (op X (M (e i))),e i⟫
  rw [adjoint_inner_left]
  exact near_positive s _

end

/-! A nested commutator controls its predecessor by cyclicity of the trace. -/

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

theorem comm_pairing (X Y : Rot E) (A : E →L[ℝ] E) :
    realTr (A*(op X*offset (turnComm X Y))) ≤ dR E*commError A Y := by
  have w : op X * offset (turnComm X Y) = op Y⁻¹*op X*op Y-op X := by
    rw [offset,turnComm,mul_sub,mul_one,← map_mul,mul_inv_cancel_left,map_mul,map_mul]
  rw [w,mul_sub,map_sub,← mul_assoc,realTr_comm _ (op Y),← mul_assoc,← mul_assoc,
    ← map_sub,← sub_mul]
  refine (le_abs_self _).trans ((realTr_bound _).trans_eq ?_)
  rw [op_right,commError_as_conjugate,norm_sub_rev]

omit [FiniteDimensional ℝ E] in
theorem error_offset (X Y : Rot E) :
    commError (offset X) Y = commError (op X) Y := by
  rw [commError,offset,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right]
  rfl

theorem turn_reverse (s : ‖offset X‖ ≤ 1/2) (Y : Rot E) :
    ‖offset (turnComm X Y)‖^2 ≤ 2*dR E * ‖offset (turnComm Y (turnComm X Y))‖ := by
  refine (turn_lower s _).trans ?_
  rw [mul_assoc,turn_norm Y,error_reversed,← error_offset,← commError_adjoint]
  exact mul_le_mul_of_nonneg_left (comm_pairing X Y _) (by norm_num)

end

/-! Length and conjugation identities for the nested commutator argument. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

omit [FiniteDimensional ℝ E]

theorem turn_word (sym : D⁻¹ = D) (x : X ∈ D^n) (y : Y ∈ D^k) :
    turnComm X Y ∈ D^(2*n+2*k) := by
  rw [turnComm,show 2*n+2*k = n+(k+n+k) by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (word_inv sym x) (mul_mem_mul (mul_mem_mul (word_inv sym y) x) y)

theorem inner_word (sym : D⁻¹ = D) (x : X ∈ D^n) (y : Y ∈ D^k) :
    X*Y*X⁻¹ ∈ D^(k+2*n) := by
  rw [show k+2*n = n+k+n by omega,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul x y) (word_inv sym x)

omit [DecidableEq (Rot E)]

theorem inner_offset (X Y : Rot E) : ‖offset (X*Y*X⁻¹)‖ = ‖offset Y‖ := by
  have h : offset (X*Y*X⁻¹) = op X*offset Y*op X⁻¹ := by
    rw [offset,offset,mul_sub,mul_one,sub_mul,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  rw [h,op_right,op_left]

theorem inner_error (X Y Z : Rot E) :
    commError (op (X⁻¹*Y*X)) Z = commError (op Y) (X*Z*X⁻¹) := by
  rw [← turn_norm,← turn_norm,← inner_offset X,turnComm,turnComm]
  simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

end

/-! Commuting uniformly with small words, and stability under products and conjugation. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

def OnBall (D : Finset (Rot E)) (L : ℕ) (δ ε : ℝ) (Y : Rot E) :=
  ∀ X ∈ D^L, ‖offset X‖ ≤ δ → commError (op Y) X ≤ ε

omit [FiniteDimensional ℝ E] in
theorem OnBall.relax (h : OnBall D L₁ δ a Y) (o : 1 ∈ D)
    (le : L₂ ≤ L₁) (inc : a ≤ b) : OnBall D L₂ δ b Y :=
  fun _ m n => (h _ (pow_subset_pow_right o le m) n).trans inc

omit [FiniteDimensional ℝ E] in
theorem OnBall.mul (h : OnBall D L₁ δ a Y)
    (g : OnBall D L₁ δ b Z) : OnBall D L₁ δ (a+b) (Y*Z) := by
  intro X m n
  rw [map_mul]
  have k := commError_mul (h X m n) (g X m n) (norm_op Y) (norm_op Z)
  rwa [one_mul,mul_one,add_comm] at k

theorem OnBall.inv (h : OnBall D L₁ δ a Y) : OnBall D L₁ δ a Y⁻¹ := by
  intro X m n
  rw [← reverse_adj,commError_adjoint]
  exact h X m n

omit [FiniteDimensional ℝ E] in
theorem OnBall.conj (h : OnBall D L₁ δ a Y) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (v : X ∈ D^n) (le : L₂+2*n ≤ L₁) : OnBall D L₂ δ a (X⁻¹*Y*X) := by
  intro Z m k
  rw [inner_error]
  exact h _ (pow_subset_pow_right o le (inner_word sym v m)) (by rwa [inner_offset])

end

/-! Tracking the two words and their uniform commutation bounds. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

structure BallWord (D : Finset (Rot E)) (L n : ℕ) (δ b : ℝ) (X : Rot E) : Prop where
  mem : X ∈ D^n
  bound : OnBall D L δ b X

omit [FiniteDimensional ℝ E] in
theorem BallWord.relax (x : BallWord D L₁ n δ b X)
    (o : 1 ∈ D) (e : L₂ ≤ L₁) (i : n ≤ k) (j : b ≤ a) : BallWord D L₂ k δ a X :=
  ⟨pow_subset_pow_right o i x.mem,x.bound.relax o e j⟩

theorem BallWord.turn (x : BallWord D L₁ n δ b X) (y : BallWord D L₁ n δ b Y)
    (sym : D⁻¹ = D) : BallWord D L₁ (4*n) δ (4*b) (turnComm X Y) := by
  refine ⟨by rw [show 4*n = 2*n+2*n by omega];exact turn_word sym x.mem y.mem,?_⟩
  rw [show 4*b = b+(b+b+b) by ring]
  exact x.bound.inv.mul ((y.bound.inv.mul x.bound).mul y.bound)

theorem OnBall.turn (y : OnBall D L₁ δ b Y) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^n) (e : L₂+2*n ≤ L₁) : OnBall D L₂ δ (2*b) (turnComm X Y) := by
  rw [turnComm,← mul_assoc,← mul_assoc,two_mul]
  exact (y.inv.conj o sym x e).mul (y.relax o (by omega) le_rfl)

end

/-! Two consecutive commutators square a common upper bound on displacement. -/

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

omit [FiniteDimensional ℝ E] in
theorem turn_scale (x : ‖offset X‖ ≤ a/2) (y : ‖offset Y‖ ≤ a/2) :
    ‖offset (turnComm X Y)‖ ≤ a^2/2 := by
  have p := (norm_nonneg _).trans x
  refine (turn_pair X Y).trans ((mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num)) y
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem turn_recover (x : ‖offset X‖ ≤ 1/2) (y : ‖offset Y‖ ≤ 1/2)
    (C : ℝ) (h : 2*dR E ≤ C) (p : 1 ≤ C) :
    (‖offset (turnComm X Y)‖/C)^4 ≤
      ‖offset (turnComm (turnComm X Y) (turnComm Y (turnComm X Y)))‖/C := by
  have cp : 0 < C := by linarith only [p]
  have w {a b : ℝ} (e : a^2 ≤ 2*dR E * b) (q : 0 ≤ b) : (a/C)^2 ≤ b/C := by
    rw [div_pow,sq C,← div_div,div_le_div_iff_of_pos_right cp,div_le_iff₀ cp,mul_comm b]
    exact e.trans (mul_le_mul_of_nonneg_right h q)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (w (turn_reverse x Y) (norm_nonneg _)) 2).trans
    (w (turn_reverse y _) (norm_nonneg _))

end

/-! Iterating two adjacent commutators and propagating the last bound backwards. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

theorem turn_induction (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (u : BallWord D L₁ n δ b X) (v : BallWord D L₁ n δ b Y)
    (x : ‖offset X‖ ≤ a/2) (y : ‖offset Y‖ ≤ a/2) (ash : a ≤ 1)
    (e : a^(2^k) ≤ δ) (len : 16^k*n ≤ L₁)
    (C : ℝ) (h : 2*dR E ≤ C) (p : 1 ≤ C) :
    (‖offset (turnComm X Y)‖/C)^(4^k) ≤ 16^k*b := by
  have cp : 0 < C := by linarith only [p]
  induction k generalizing n a b X Y with
  | zero =>
    rw [pow_zero,one_mul] at len
    rw [pow_zero,pow_one] at e
    rw [pow_zero,pow_one,pow_zero,one_mul]
    refine (div_le_self (norm_nonneg _) p).trans ?_
    rw [turn_norm,error_reversed]
    exact v.bound _ (pow_subset_pow_right o len u.mem)
      (by linarith only [x,e,norm_nonneg (offset X)])
  | succ k ih =>
    have ap : 0 ≤ a := by linarith only [x,norm_nonneg (offset X)]
    have sq := pow_le_of_le_one ap ash (by decide : 2 ≠ 0)
    have f := u.turn v sym
    have g := (v.relax o le_rfl (by omega : n ≤ 4*n) (by linarith only [bp] : b ≤ 4*b)).turn f sym
    have i := turn_scale x y
    have j := turn_scale y (i.trans (by linarith only [sq] : a^2/2 ≤ a/2))
    rw [show 4*(4*n) = 16*n by omega,show 4*(4*b) = 16*b by ring] at g
    rw [pow_succ' 2,pow_mul] at e
    rw [pow_succ 16,mul_assoc] at len
    have t := ih (by positivity : 0 ≤ 16*b)
      (f.relax o le_rfl (by omega) (by linarith only [bp])) g i j (sq.trans ash) e len
    rw [pow_succ' 4,pow_mul,pow_succ (16:ℝ),mul_assoc]
    exact (pow_le_pow_left₀ (by positivity) (turn_recover (x.trans (by linarith only [ash]))
      (y.trans (by linarith only [ash])) C h p) _).trans t

end

/-! Choosing the depth so the last commutator reaches the known small ball. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem turn_depth (big : 120000000 ≤ t) :
    ∃ k : ℕ, (1/2:ℝ)^(2^k) ≤ invPower t 3000000001 ∧
      4^k ≤ t^8 ∧ 16^k ≤ t^16 := by
  let k := Nat.log 2 (t^3)+1
  have p : 0 < t := by omega
  have i : t^3 ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have j : 2^k ≤ t^4 := by
    rw [show k = Nat.log 2 (t^3)+1 by rfl,pow_succ,pow_succ t 3]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) (by omega)
  have v : 3000000001 ≤ t^2 := by
    exact le_trans (by decide : 3000000001 ≤ 120000000^2) (Nat.pow_le_pow_left big 2)
  have h := poly_under big (n:=t^3000000001) le_rfl v (by decide : 3 ≤ 3)
  refine ⟨k,?_,?_,?_⟩
  · rw [one_div,inv_pow,invPower,inv_le_inv₀ (by positivity) (power_pos (by omega) _)]
    exact h.trans (by unfold tower; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) i)
  · rw [show (4:ℕ)=2^2 by decide,show (8:ℕ)=4*2 by decide,pow_mul t,← pow_mul,mul_comm 2 k,pow_mul]
    exact Nat.pow_le_pow_left j 2
  change ((2:ℕ)^4)^k ≤ t^(4*4)
  rw [pow_mul t,← pow_mul,mul_comm 4 k,pow_mul]
  exact Nat.pow_le_pow_left j 4

end

/-! Quantifying the fourth-root losses in the reverse iteration. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem turn_price (big : 120000000 ≤ t) (r : k ≤ t^8) :
    (tower t 26238603)^2*((tower t 26238603)^2)^k ≤ tower t 26239270 := by
  have p : 0 < t := by omega
  have h : 0 < t^8 := by positivity
  have g : 2*(1+k) ≤ t^9 := by
    rw [pow_succ' t 8]
    exact le_trans (by omega : 2*(1+k) ≤ 4*t^8) (Nat.mul_le_mul_right _ (by omega))
  rw [← pow_succ',← pow_mul]
  rw [add_comm 1 k] at g
  unfold tower
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ g).trans
    ((pow_add t 26238603 9).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

theorem turn_root (h : 1 ≤ a) (q : 0 < b) (p : 0 ≤ δ) (n : 0 < k)
    (e : (δ/a)^k ≤ a*(a*b⁻¹)) (c : a^2*(a^2)^k ≤ b) : δ ≤ a⁻¹ := by
  have i : 0 < a := by linarith only [h]
  have l : a*(a*b⁻¹) ≤ ((a^2)⁻¹)^k := by
    rw [← mul_assoc,← sq,inv_pow,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ q (by positivity),one_mul]
    exact c
  have u := (pow_le_pow_iff_left₀ (div_nonneg p i.le) (by positivity) n.ne').mp (e.trans l)
  rwa [sq,mul_inv,← div_eq_mul_inv,div_le_div_iff_of_pos_right i] at u

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
