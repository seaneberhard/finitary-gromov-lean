/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhNormalSpread

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Consecutive commutators when the first word is small only in normalized Hilbert--Schmidt norm. -/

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

theorem hs_left (M N : E →L[ℝ] E) : ‖vec (M*N)‖^2 ≤ ‖M‖^2 * ‖vec N‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  rw [vec_norm e,vec_norm e,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm (N (e i))) 2

theorem hs_right (M N : E →L[ℝ] E) : ‖vec (M*N)‖^2 ≤ ‖N‖^2 * ‖vec M‖^2 := by
  rw [← vec_adjoint (M*N),transpose_mul]
  exact (hs_left _ _).trans_eq (by rw [adjoint.norm_map,vec_adjoint])

theorem hs_pair (X : Rot E) (M : E →L[ℝ] E) :
    ‖vec M‖^2 ≤ 2*realTr (adjoint M*(op X*M)) + ‖M‖^2*‖vec (offset X)‖^2 := by
  have g := hs_right (offset X) M
  have h := (abs_le.mp (abs_real_inner_le_norm (vec M) (vec (offset X*M)))).1
  have p := sq_nonneg (‖vec M‖ - ‖vec (offset X*M)‖)
  rw [show vec (offset X*M) = vec (op X*M) - vec M by
    rw [offset,sub_mul,one_mul,vec_sub],inner_sub_right,real_inner_self_eq_norm_sq,
    vec_trace,← vec_sub,show op X*M-M = offset X*M by rw [offset,sub_mul,one_mul]] at h
  change -(‖vec M‖*‖vec (offset X*M)‖) ≤ _ at h
  linarith only [g,h,p]

theorem energy_reverse (h : EnergyBound (turnComm X Y) ε)
    (v : ‖vec (offset X)‖^2 ≤ dR E/8)
    (p : 0 < dR E) :
    ‖offset (turnComm X Y)‖^2 ≤ 16*commError (op (turnComm X Y)) Y + 2*ε := by
  let A := offset (turnComm X Y)
  have t := comm_pairing X Y (adjoint A)
  rw [commError_adjoint] at t
  have b := hs_pair X A
  have e := mul_le_mul_of_nonneg_left v (sq_nonneg ‖A‖)
  unfold EnergyBound at h
  unfold A at b e t
  rw [error_offset] at t
  apply le_of_mul_le_mul_left _ p
  linarith only [t,h,b,e]

end

/-! Word lengths for the normal commutator argument. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem height_const (big : 120000000 ≤ t) (l : n ≤ 80000) (h : 2 ≤ k) :
    n ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),height_cast]
  exact le_trans (by exact_mod_cast l : (n:ℝ) ≤ 80000) (tower_big (by omega) _ h)

theorem height_factor (big : 120000000 ≤ t) (l : n ≤ heightN t k) (j₀ : 2 ≤ k)
    (h : k < m) (small : j ≤ 80000) : j*n ≤ heightN t m := by
  refine (Nat.mul_le_mul (height_const big small j₀) l).trans ?_
  rw [← sq]
  exact height_raise big h (by omega)

theorem window_add (big : 120000000 ≤ t) (η : ℝ) (p : 2 ≤ k)
    (a : n ≤ k) (b : k < m) : windowN t k η + windowN t n η ≤ windowN t m η := by
  refine (Nat.add_le_add_left (window_mono big a η) _).trans ?_
  rw [← two_mul]
  exact window_mul big b (height_const big (by decide) p) η

theorem normal_span (big : 120000000 ≤ t) (le : n ≤ heightN t 26233937) (η : ℝ) :
    n*(3*windowN t 26237270 η) ≤ windowN t 26237937 η ∧
    windowN t 26237937 η + 2*windowN t 26237270 η ≤ reachNear t η ∧
    (n:ℝ) ≤ tower t 26238603 := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_left_comm,← mul_assoc]
    exact window_mul big (by decide) (height_factor big le (by decide) (by decide) (by decide)) η
  · have r := window_mono big (by decide : 26237270 ≤ 26237937) η
    refine le_trans (by omega : _ ≤ 3*windowN t 26237937 η) ?_
    exact window_mul big (by decide : 26237937 < 26239270)
      (height_const big (by decide) (by decide)) η
  rw [← height_cast]
  exact_mod_cast le.trans (height_le big (by decide : 26233937 ≤ 26238603))

end

/-! The ordinary word bound and the fixed operator ball test at the longest normal length. -/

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

theorem FieldDesign.normal_long (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (le : n ≤ heightN t 26233937) :
    X ∈ (relatives s B)^windowN t 26237937 η := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  apply pow_subset_pow_right o (normal_span z.big le η).1
  exact u.mem (relatives_inv s B)
    (m.words.trans (pow_subset_pow_right o (z.short_to_law.trans (window_base _ _ _))))

theorem FieldDesign.normal_test (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X) :
    OnBall (relatives s B) (windowN t 26237937 η) (1/8)
      ((n:ℝ)*(tower t 26237270)⁻¹) X := by
  have l := (normal_span z.big (le_refl (heightN t 26233937)) η).2.1
  apply u.test (rel_one z.ne) (relatives_inv s B) _ l
  intro Z v Y y k
  rw [error_reversed]
  exact m.quiet_ball z v y k

theorem FieldDesign.normal_ball (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (le : n ≤ heightN t 26233937) :
    let N := reachNear t η
    BallWord (relatives s B) (conjugateCost t (6*N) η+2*N) N
      (invPower t 3000000001) ((n:ℝ)*(tower t 26239270)⁻¹) X := by
  let N := reachNear t η
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := (normal_span z.big le η).2.1
  obtain ⟨b,c⟩ := near_span z.big η
  refine ⟨pow_subset_pow_right o (by omega : windowN t 26237937 η ≤ N)
    (m.normal_long z u le),?_⟩
  exact u.test o (relatives_inv s B) (fun _ e => (m.ball_start z e c b).bound) (by omega)

end

/-! Column control in every frame used by a normal word near the identity. -/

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

theorem FieldDesign.normal_columns (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (le : n ≤ heightN t 26233937) (sm : ‖offset X‖ ≤ 1/4)
    (V : Rot E) (v : V ∈ (relatives s B)^windowN t 26237270 η) :
    GoodColumns J K Q (op (V⁻¹*X*V)) (tower t 26237937)⁻¹ ∧
      GoodColumns J K Q (adjoint (op (V⁻¹*X*V))) (tower t 26237937)⁻¹ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  let N := reachNear t η
  have wt := m.normal_ball z u le
  obtain ⟨_,a,b⟩ := normal_span z.big le η
  have w : V ∈ (relatives s B)^N := pow_subset_pow_right o (by unfold N;omega) v
  have d := wt.conj o (relatives_inv s B) w le_rfl
  have p := (inv_pos.mpr (tower_pos t 26239270)).le
  have c := mul_le_mul_of_nonneg_right b p
  exact m.near_both z (d.relax o le_rfl (by omega : N+2*N ≤ 6*N) le_rfl)
    (mul_nonneg (by positivity) p) c ((shifted_size _ _).le.trans sm) le_rfl

end

/-! Elementary bookkeeping with inverse scales and integer lengths. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem inv_step (big : 120000000 ≤ t) (h : j ≤ k) :
    (tower t k)⁻¹ ≤ (tower t j)⁻¹ := inv_anti₀ (tower_pos _ _) (tower_mono (by omega) h)

theorem inv_gap (big : 120000000 ≤ t) (h : j < k) (g : a ≤ tower t j) (v : m+1 ≤ t) :
    a*(tower t k)⁻¹ ≤ ((tower t j)⁻¹)^m := by
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right g (pow_nonneg (tower_pos _ _).le _)).trans
    ((pow_succ' _ _).symm.le.trans (tower_raise (by omega) h v))

theorem inv_fee (big : 120000000 ≤ t) (h : j < k) (g : a ≤ tower t j) :
    a*(tower t k)⁻¹ ≤ (tower t j)⁻¹ := by
  simpa only [pow_one] using inv_gap big h g (by omega : 1+1 ≤ t)

theorem inv_const (big : 120000000 ≤ t) (h : j < k) (p : 2 ≤ j) (g : a ≤ 80000) :
    a*(tower t k)⁻¹ ≤ (tower t j)⁻¹ :=
  inv_fee big h (g.trans (tower_big (by omega : 6000001 ≤ t) _ p))

theorem inv_count (big : 120000000 ≤ t) (l : n ≤ heightN t u) (p : 2 ≤ u)
    (r : u < j) (h : j < k) (g : a ≤ 80000) :
    a*(n:ℝ)*(tower t k)⁻¹ ≤ (tower t j)⁻¹ := by
  apply inv_fee big h
  have v : (n:ℝ) ≤ tower t u := by rw [← height_cast];exact_mod_cast l
  refine (mul_le_mul (g.trans (tower_big (by omega : 6000001 ≤ t) _ p)) v (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) r (by omega)

end

/-! Numerical margins for the fixed-radius and thin-image arguments. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem six_tiny (big : 120000000 ≤ t) (le : tower t 26268770 ≤ (n:ℝ))
    (h : j ≤ 26268770) :
    ((n:ℝ)^6)⁻¹ ≤ (tower t j)⁻¹ :=
  inv_anti₀ (tower_pos _ _) (((tower_mono (by omega) h).trans le).trans
    (le_self_pow₀ ((tower_one _ _).trans le) (by decide)))

theorem normal_margin (big : 120000000 ≤ t) (le : tower t 26268770 ≤ (m:ℝ))
    (low : n ≤ heightN t 26233937) :
    16*(tower t 26237937)⁻¹ ≤ ((tower t 26237270)⁻¹)^2 ∧
    32*(tower t 26237937)⁻¹ ≤ (tower t 26236603)⁻¹ ∧
    (n:ℝ)*(((m:ℝ)^6)⁻¹*2+2*(tower t 26237270)⁻¹) ≤ (tower t 26236603)⁻¹ ∧
    (n:ℝ)*(tower t 26237270)⁻¹ ≤ (tower t 26236603)⁻¹ := by
  have h := inv_count big low (by decide) (by decide : 26233937 < 26236603)
    (by decide : 26236603 < 26237270) (by norm_num : (4:ℝ) ≤ 80000)
  have u := mul_le_mul_of_nonneg_left (six_tiny big le (by decide : 26237270 ≤ 26268770))
    (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨inv_gap big (by decide) ((by norm_num : (16:ℝ) ≤ 80000).trans
    (tower_big (by omega) _ (by decide))) (by omega),inv_const big (by decide) (by decide)
      (by norm_num),?_,?_⟩
  · linarith only [u,h]
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (inv_nonneg.mpr (tower_pos t 26237270).le)]

theorem normal_residual (big : 120000000 ≤ t) (le : tower t 26268770 ≤ (m:ℝ))
    (low : n ≤ heightN t 26233270) :
    (n:ℝ)*(((m:ℝ)^6)⁻¹ + 2*(tower t 26233937)⁻¹) ≤ 1/100000 := by
  have h := inv_count big low (by decide) (by decide : 26233270 < 26233603)
    (by decide : 26233603 < 26233937) (by norm_num : (6:ℝ) ≤ 80000)
  have u := mul_le_mul_of_nonneg_left (six_tiny big le (by decide : 26233937 ≤ 26268770))
    (Nat.cast_nonneg (α:=ℝ) n)
  have v := inv_anti₀ (by norm_num : (0:ℝ) < 80000)
    (tower_big (by omega : 6000001 ≤ t) 26233603 (by decide))
  linarith only [u,h,v]

end

/-! Uniform displacement and commutation for normal words on a fixed operator ball. -/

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

theorem FieldDesign.normal_energy (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (le : n ≤ heightN t 26233937) (sm : ‖offset X‖ ≤ 1/4) :
    EnergyBound X (tower t 26236603)⁻¹ := by
  obtain ⟨a,b,c,_⟩ := normal_margin z.big z.large le
  have d := (pulse_ranks z.big z.high.le m.rank).1
  exact u.spread z.units m.field (by omega) (by omega) m.quiet
    (by positivity) (inv_nonneg.mpr (tower_pos _ _).le) (inv_nonneg.mpr (tower_pos _ _).le)
    a (m.normal_columns z u le sm) b c

theorem FieldDesign.normal_commute (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (v : NormalWord ((relatives s B)^windowN t 26237270 η) T k Y)
    (l : n ≤ heightN t 26233937) (r : k ≤ heightN t 26233937)
    (sm : ‖offset X‖ ≤ 1/8) :
    commError (op X) Y ≤ (tower t 26236603)⁻¹ := by
  rw [error_reversed]
  exact (m.normal_test z v _ (m.normal_long z u l) sm).trans
    (normal_margin z.big z.large r).2.2.2

theorem FieldDesign.normal_good (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26237270 η) T n X)
    (v : NormalWord ((relatives s B)^windowN t 26237270 η) T n Y)
    (l : n ≤ heightN t 26233270)
    (sm : ‖vec (offset X)‖^2 ≤ dR E/8) (q : commError (op X) Y ≤ 1/8) :
    commError (op X) Y ^ 2 ≤ (tower t 26235270)⁻¹ := by
  have a := height_factor z.big l (by decide) (by decide : 26233270 < 26233937)
    (by decide : 4 ≤ 80000)
  have e : ‖offset (turnComm X Y)‖ ≤ 1/8 := (turn_norm _ _).le.trans q
  have w := m.normal_energy z (u.turn v) a (e.trans (by norm_num))
  have c := m.normal_commute z (u.turn v) v a (by omega) e
  have h := z.high
  have d : 0 < dR E := by unfold dR;exact_mod_cast (by omega : 0 < finrank ℝ E)
  rw [← turn_norm]
  refine (energy_reverse w sm d).trans ?_
  linarith only [c,inv_const z.big (by decide : 26235270 < 26236603)
    (by decide) (by norm_num : (18:ℝ) ≤ 80000)]

end

/-! An operator norm test for pairs whose commutator belongs to the fixed ball. -/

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

theorem offset_reverse (X Y : Rot E) :
    ‖offset Y*offset X‖ = ‖offset X*offset Y‖ := by
  have a : adjoint (offset X) = -(op X⁻¹*offset X) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,mul_sub,← map_mul,inv_mul_cancel,map_one,
      mul_one,neg_sub]
  have b : adjoint (offset Y) = -(offset Y*op Y⁻¹) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,← map_mul,mul_inv_cancel,map_one,
      one_mul,neg_sub]
  rw [← adjoint.norm_map (offset Y*offset X),transpose_mul,a,b,neg_mul_neg,mul_assoc,
    op_left,← mul_assoc,op_right]

theorem offset_product (X Y : Rot E) :
    commError (op X) Y ≤ 2*‖offset X*offset Y‖ := by
  have e : offset X*offset Y-offset Y*offset X = op X*op Y-op Y*op X := by
    simp only [offset,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [commError,← e,two_mul,← offset_reverse X Y]
  exact (norm_sub_le _ _).trans_eq (by rw [offset_reverse])

theorem cross_product (X R S : Rot E) :
    ‖cross (halfOffset X) R S‖ =
      (1/4:ℝ)*‖offset (R⁻¹*X*R)*offset (S⁻¹*X*S)‖ := by
  have e : offset (R⁻¹*X*R)*offset (S⁻¹*X*S) =
      op R⁻¹*(offset X*op (R*S⁻¹)*offset X)*op S := by
    simp only [offset,shift_back,back,reverse_adj,map_mul (op (E:=E)) R S⁻¹]
    simp only [mul_assoc]
  rw [e,op_right,op_left,cross,halfOffset,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,norm_smul]
  norm_num

theorem cross_good (X R S : Rot E)
    (h : ‖cross (halfOffset X) R S‖ ≤ 1/100) :
    commError (op (R⁻¹*X*R)) (S⁻¹*X*S) ≤ 1/8 := by
  rw [cross_product] at h
  exact (offset_product _ _).trans (by linarith only [h])

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
