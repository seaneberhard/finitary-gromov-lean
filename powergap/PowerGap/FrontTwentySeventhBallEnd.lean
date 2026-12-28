/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhBallConj

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The good columns of a word in the fixed operator ball are exponentially close to their field lines. -/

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

def conjugateCost (t n : ℕ) (η : ℝ) : ℕ :=
  t^16*(n+2*reachField η (tower t 26268770))+2*reachField η (tower t 26268770)

theorem FieldDesign.near_off (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (cert : BallWord (relatives s B) L₁ n (invPower t 3000000001) b X)
    (bp : 0 ≤ b) (c : b ≤ tower t 26238603*(tower t 26239270)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 26237937)⁻¹ := by
  obtain ⟨u,w⟩ := root_window z.big
  obtain ⟨v,g⟩ := pair_margin z.big z.dim w
  have o : 1 ∈ relatives s B := rel_one z.ne
  intro x f d
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr (tower_pos _ _)).le (by decide : 4 ≠ 0)).mp
  refine (pair_fourth (m.pulse_data z w) f d ?_ v).trans g
  intro r hr l hl
  exact cert.near_conjugates z.big z.dim o (relatives_inv s B) bp e len c
    (m.atom o hr) (m.atom o hl)

theorem FieldDesign.near_both (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (cert : BallWord (relatives s B) L₁ n (invPower t 3000000001) b X)
    (bp : 0 ≤ b) (c : b ≤ tower t 26238603*(tower t 26239270)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 26237937)⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t 26237937)⁻¹ := by
  rw [reverse_adj]
  exact ⟨m.near_off z cert bp c e len,m.near_off z (cert.inv (relatives_inv s B)) bp c
    ((shift_inverse _).le.trans e) len⟩

end

/-! Two off-line bounds control the difference of conjugate operators. -/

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

theorem subtract_columns (w : GoodColumns J K Q M a) (v : GoodColumns J K Q N a) :
    GoodColumns J K Q (M-N) (2*a) := by
  intro x f n
  rw [offLine,sub_apply,map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (w x f n) (v x f n))

theorem turn_control (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b)
    (u : GoodColumns J K Q (op X) a ∧ GoodColumns J K Q (adjoint (op X)) a)
    (w : GoodColumns J K Q (op (Z⁻¹*X*Z)) a ∧ GoodColumns J K Q (adjoint (op (Z⁻¹*X*Z))) a)
    (v : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖) (j : J*op Z = op Z*J) (k : K*op Z = op Z*K) :
    commError (op X) Z ≤ dR E*(dR E*(8*(2*a)+2*b)+2*a) := by
  rw [← turn_norm,turnComm,relative_norm]
  exact total_test s f dim (by positivity) (by positivity) (subtract_columns w.1 u.1)
    (by rw [map_sub];exact subtract_columns w.2 u.2)
    (quiet_corner X v q) (twist_cancel X j k)

end

/-! Paying for the dimension and square root in the final trace estimate. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem fixed_ball_margin (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (dp : 1 ≤ (d:ℝ)) (low : tower t 26268770 ≤ a) :
    let r := (tower t 26237937)⁻¹
    let e := ((a:ℝ)^6)⁻¹
    2*(d:ℝ)*((d:ℝ)*((d:ℝ)*(8*(2*r)+2*e)+2*r)) ≤ ((tower t 26237270)⁻¹)^2 := by
  let r := (tower t 26237937)⁻¹
  have tp : 6000001 ≤ t := by omega
  have rp : 0 ≤ r := (inv_pos.mpr (tower_pos _ _)).le
  have g : (a^6)⁻¹ ≤ r := inv_anti₀ (tower_pos _ _)
    (((tower_mono tp (by decide)).trans low).trans
      (le_self_pow₀ ((tower_one _ _).trans low) (by decide)))
  have n : (d:ℝ)*(8*(2*r)+2*(a^6)⁻¹)+2*r ≤ (d:ℝ)*(20*r) := by
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d),
      le_mul_of_one_le_left rp dp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (Nat.cast_nonneg d))
    (by positivity : 0 ≤ 2*(d:ℝ))).trans ?_
  rw [show 2*(d:ℝ)*((d:ℝ)*((d:ℝ)*(20*r))) = (40*(d:ℝ)^3)*r by ring]
  have b : 40*(d:ℝ)^3 ≤ tower t 26237270 := by
    have j : (40:ℝ) ≤ tower t 3 := le_trans (by norm_num) (tower_big tp _ (by decide))
    exact (mul_le_mul j (pow_le_pow_left₀ (by positivity) (dim_ceiling big dim) 3)
      (by positivity) (tower_pos _ _).le).trans ((pow_succ' _ 3).symm.le.trans
        (tower_raise tp (by decide) (by omega)))
  unfold r
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((pow_succ' _ 2).symm.le.trans (tower_raise tp (by decide) (by omega)))

end

/-! The word budget for the fixed-radius commutation estimate. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def reachNear (t : ℕ) (η : ℝ) := 2^(t^26239270)*reachField η (tower t 26268770)

theorem near_span (big : 120000000 ≤ t) (η : ℝ) :
    let n := reachNear t η
    reachField η (tower t 26268770) ≤ n ∧
      2*(conjugateCost t (6*n) η+4*n)+2*n ≤ reachLong t η := by
  have h : 6000001 ≤ t := by omega
  let q := reachField η (tower t 26268770)
  let b : ℕ := 2^(t^26239270)
  have l : 30*t^16 ≤ b := by
    have j : 30*t^16 ≤ t^17 := by rw [pow_succ' t 16];exact Nat.mul_le_mul_right _ (by omega)
    have v := poly_under big j ((by omega : 17 ≤ t).trans (Nat.le_self_pow (by decide) _))
      (by decide : 3 ≤ 26239270)
    unfold tower at v
    unfold b
    exact_mod_cast v
  have s : b^2 ≤ 2^(t^26239937) := by
    have v := tower_raise h (by decide : 26239270 < 26239937) (by omega : 2 ≤ t)
    unfold tower at v
    unfold b
    exact_mod_cast v
  have e : q ≤ b*q := Nat.le_mul_of_pos_left _ (by unfold b;positivity)
  have i : b*q ≤ t^16*(b*q) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have u : t^16*(6*(b*q)+2*q) ≤ 8*(t^16*(b*q)) := by
    rw [mul_left_comm 8]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨e,?_⟩
  change 2*(t^16*(6*(b*q)+2*q)+2*q+4*(b*q))+2*(b*q) ≤ 2^(t^26239937)*q
  refine le_trans (by omega : _ ≤ 30*(t^16*(b*q))) ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ l).trans ((mul_assoc b b q).symm.le.trans
    (Nat.mul_le_mul_right _ (by rw [← sq];exact s)))

end

/-! All separated words satisfy the common test on polynomially small rotations. -/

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

theorem FieldData.short_to_law (z : FieldData t p s B J K η) :
    p^4 ≤ reachField η (tower t 26268770) :=
  reach_lower z.room.2.1 (tower_pos _ _) z.large ((tower_one _ _).trans z.large)
    ((le_mul_of_one_le_right z.room.2.1.le (tower_one _ _)).trans z.small)

theorem FieldDesign.ball_start (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (len : 2*L₁+2*n ≤ reachLong t η)
    (le : reachField η (tower t 26268770) ≤ n) :
    BallWord (relatives s B) L₁ n (invPower t 3000000001) (tower t 26239270)⁻¹ Z := by
  have v : Z ∈ (relatives s B)^n :=
    pow_subset_pow_right (rel_one z.ne) (z.short_to_law.trans le) (m.words h)
  refine ⟨v,?_⟩
  intro X x a
  rw [error_reversed,← turn_norm,turnComm,relative_norm]
  exact (m.quiet_step z h (pow_subset_pow_right (rel_one z.ne) len
    (turn_word (relatives_inv s B) x v)) a).le

theorem BallWord.initial (m : BallWord D (L₁+4*n) n δ b Z)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (v : X ∈ D^n) :
    BallWord D L₁ (6*n) δ (2*b) (turnComm X Z) ∧
    BallWord D L₁ (6*n) δ (2*b) (Z⁻¹*turnComm X Z*Z) := by
  have w : BallWord D (L₁+2*n) (4*n) δ (2*b) (turnComm X Z) := by
    refine ⟨?_,m.bound.turn o sym v (by omega)⟩
    rw [show 4*n = 2*n+2*n by omega]
    exact turn_word sym v m.mem
  refine ⟨w.relax o (by omega) (by omega) le_rfl,?_⟩
  rw [show 6*n = 4*n+2*n by omega]
  exact w.conj o sym m.mem le_rfl

end

/-! A fixed operator-norm ball commutes exponentially well with the separated family. -/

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

theorem FieldDesign.quiet_ball (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (x : X ∈ (relatives s B)^reachNear t η) (u : ‖offset X‖ ≤ 1/8) :
    commError (op X) Z ≤ (tower t 26237270)⁻¹ := by
  obtain ⟨q,k⟩ := near_span z.big η
  have cert := m.ball_start z h k q
  obtain ⟨f,g⟩ := cert.initial (rel_one z.ne) (relatives_inv s B) x
  have l : ‖offset (turnComm X Z)‖ ≤ 1/4 :=
    (turn_first X Z).trans (by linarith only [u])
  have tp := z.big
  have r : (2:ℝ) ≤ tower t 26238603 :=
    le_trans (by norm_num) (tower_big (by omega) _ (by decide))
  have o := (inv_pos.mpr (tower_pos t 26239270)).le
  have w := mul_le_mul_of_nonneg_right r o
  have y := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) o
  have a := m.near_both z f y w l le_rfl
  have b := m.near_both z g y w ((shifted_size _ _).le.trans l) le_rfl
  have v := (pulse_ranks z.big z.high.le m.rank).1
  have d : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have i := turn_control z.units m.field (by omega) (inv_pos.mpr (tower_pos _ _)).le
    (by positivity) a b (m.quiet Z h) (word_central z.left (m.words h))
    (word_central z.right (m.words h))
  have j := turn_reverse (u.trans (by norm_num)) Z
  rw [turn_norm Z,error_reversed Z,turn_norm] at j
  exact le_of_sq_le_sq (j.trans ((mul_le_mul_of_nonneg_left i
    (mul_nonneg (by norm_num) (dR_nonneg _))).trans
      (fixed_ball_margin z.big z.dim d z.large))) (inv_pos.mpr (tower_pos _ _)).le

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
