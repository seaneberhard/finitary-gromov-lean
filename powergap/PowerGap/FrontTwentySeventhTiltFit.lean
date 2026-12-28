/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhPairProjection

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The normalized mean of the conjugates of a low-rank projection is a covariance. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

def normalizedTilt (law : Law E) (P : Submodule ℝ E) (μ : ℝ) :=
  μ⁻¹ • law.mean (tilted P)

theorem trace_tilt (P : Submodule ℝ E) (U : Rot E) :
    realTr (tilted P U) ≤ (finrank ℝ P:ℝ) := by
  have h := tilted_test P U 1
  rw [mul_one,vec_trace,adjoint_one,one_mul] at h
  exact h.le.trans (tilted_rank P U)

theorem trace_tilt_mean (P : Submodule ℝ E) (law : Law E) :
    realTr (law.mean (tilted P)) ≤ (finrank ℝ P:ℝ) := by
  rw [Law.mean,map_sum]
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*(finrank ℝ P:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (trace_tilt _ _) (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

theorem tilt_cov (law : Law E) (mp : 0 < μ) (rk : (finrank ℝ P:ℝ) ≤ μ) :
    Covariance (normalizedTilt law P μ) := by
  constructor
  · intro x y
    have e : ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫ :=
      tilted_symmetric law P x y
    change ⟪normalizedTilt law P μ x,y⟫ = ⟪x,normalizedTilt law P μ y⟫
    rw [normalizedTilt,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,e]
  · intro x
    rw [real_inner_comm,normalizedTilt,smul_apply,real_inner_smul_right]
    apply mul_nonneg (by positivity)
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun i hi => mul_nonneg (law.pos i hi) (sq_nonneg _)
  intro b
  rw [← realTr_basis b,normalizedTilt,map_smul,smul_eq_mul,inv_mul_le_iff₀ mp,mul_one]
  exact (trace_tilt_mean P law).trans rk

end

/-! Move each current error into a position with small mean square outside a common projection. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

theorem tilt_shrink (law : Law E) (ap : 0 ≤ a)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ a*‖x‖^2)
    (T : E →L[ℝ] E) :
    law.mean (fun U => ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2) ≤ a*‖vec T‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  simp only [mul_assoc]
  rw [← tilted_average,pair_inner b,mat_vec,mat_vec,vec_norm b,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm]
  exact (q _ (proj_mem Qᗮ (T (b i)))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Qᗮ.norm_starProjection_apply_le _) 2) ap)

theorem mean_limit (mp : 0 < μ) (pay : μ*a*b ≤ 1) (bp : 0 < b)
    {x : E} (u : ⟪normalizedTilt law P μ x,x⟫ ≤ a*‖x‖^2) :
    ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2 := by
  rw [normalizedTilt,smul_apply,real_inner_smul_left,inv_mul_le_iff₀ mp,← mul_assoc] at u
  rw [← one_div]
  exact u.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ bp).mpr pay) (sq_nonneg _))

variable [DecidableEq (Rot E)]

theorem turn_pick (one : 1 ∈ D) (word : law.Short D n) (bp : 0 < b)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2)
    (T : E →L[ℝ] E) :
    ∃ U ∈ D^n, ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2*b ≤ ‖vec T‖^2 := by
  obtain ⟨U,h,e⟩ := short_min one word (fun V => ‖vec (tilted P V * Qᗮ.starProjection * T)‖^2)
  refine ⟨U,h,?_⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ bp).mp (e.trans (tilt_shrink law (by positivity) q T))

end

/-! Short averaging of conjugated projections with room for transporting the tests. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

omit [FiniteDimensional ℝ E] in
theorem orient_length (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) :
    (↑(j*n:ℕ):ℝ)*δ ≤ a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have p : 0 < a := by linarith
  rw [← one_div,le_div_iff₀ p,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ = j*(δ*a^4)*n/a := by field_simp
    _ ≤ 2*n/a := by gcongr
    _ ≤ 1*a^2 := by
      rw [div_le_iff₀ p,one_mul]
      exact (mul_le_mul (by nlinarith : 2 ≤ a^2) size (by positivity)
        (by positivity)).trans_eq rfl

variable [DecidableEq (Rot E)]

theorem orient_law (D : Finset (Rot E)) (big : 80000 ≤ a) (dp : 0 < δ)
    (size : (↑(l*(finrank ℝ E)^2+0+1:ℕ):ℝ) ≤ a)
    (sm : δ*a^4 ≤ 1) (box : 2+δ ≤ 2^l*δ) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ (q:ℝ)*δ ≤ a⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (δ*a^5) := by
  have p : 0 < a := by linarith
  have ep : 0 < δ*a^4 := by positivity
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp box lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  refine ⟨law,_,w,orient_length big dp size hi,?_⟩
  intro P V hv
  have m := tilted_fix P fix dp.le ep.le V hv
  have l := le_mul_of_one_le_right dp.le (one_le_pow₀ (show 1 ≤ a by linarith) (n:=4))
  have u : 8*(δ*a^4) ≤ δ*a^5 := by
    rw [pow_succ _ 4,← mul_assoc δ,mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) ep.le
  exact m.trans (by linarith only [l,u,mul_le_of_le_one_right dp.le sm])

end

/-! The covering cost for a finite projection law is below the scalar mesh. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ} {a b : ℝ}

theorem orient_count (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    (↑(t^27187999*d^2+0+1:ℕ):ℝ) ≤ tower t 26268770 := by
  have h : 6000001 ≤ t := by omega
  obtain ⟨p,m,_⟩ := pair_room big
  have one : 2 ≤ pairScale t := by linarith
  have a := (show (d:ℝ) ≤ power t 71300000 from Nat.cast_le.mpr dim).trans m
  have c := ((power_mono h (by decide : 27187999 ≤ (71300000:ℕ)))).trans m
  have q : 1 ≤ pairScale t := by linarith
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
  calc
    _ ≤ pairScale t*(pairScale t)^2+1 :=
      add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
        (zero_le_one.trans q)) le_rfl
    _ ≤ pairScale t ^ 4 := by
      rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
      linarith only [one_le_pow₀ q (n:=3),
        mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
    _ ≤ _ := tower_raise h (by decide) (by omega)

theorem orient_box (big : 120000000 ≤ t) (low : (tower t 27187998)⁻¹ ≤ δ) (tiny : δ ≤ 1) :
    2+δ ≤ 2^(t^27187999)*δ := by
  have b : 6000001 ≤ t := by omega
  have p := tower_pos t 27187998
  have a : 3 ≤ tower t 27187998 := le_trans (by norm_num) (tower_big b _ (by decide))
  have r : (tower t 27187998)^2 ≤ tower t 27187999 := tower_raise b (by decide) (by omega)
  have l : 3*tower t 27187998 ≤ tower t 27187999 :=
    (mul_le_mul_of_nonneg_right a p.le).trans ((sq _).symm.le.trans r)
  refine (by linarith : 2+δ ≤ 3).trans ?_
  exact ((le_mul_inv_iff₀ p).mpr l).trans
    (mul_le_mul_of_nonneg_left low (tower_pos _ _).le)

end

/-! Time available after reserving a fixed number of powers of the scalar mesh. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

def clockAt (t : ℕ) (η : ℝ) (k : ℕ) := η*(tower t 26268770)^k

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem clock_add : clockAt t η (k+l) = clockAt t η k*(tower t 26268770)^l := by
  rw [clockAt,clockAt,pow_add,mul_assoc]

theorem FieldData.later (z : FieldData t p s B J K η) (stop : k ≤ t) :
    (tower t 27187998)⁻¹ ≤ clockAt t η k ∧
    clockAt t η k ≤ η*tower t 26278770 ∧ clockAt t η k ≤ ((p:ℝ)^24)⁻¹ ∧
    clockAt t η k ≤ 1 := by
  have hi := z.big
  have m := z.room.2.1.le
  have a : clockAt t η k ≤ η*tower t 26278770 :=
    mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) m
  have b := a.trans z.small
  exact ⟨z.low.trans (le_mul_of_one_le_right m (one_le_pow₀ (tower_one _ _))),
    a,b,b.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ((tower_one _ _).trans z.large)))⟩

theorem FieldData.positive (z : FieldData t p s B J K η) (k : ℕ) :
    0 < clockAt t η k := mul_pos z.room.2.1 (pow_pos (tower_pos _ _) _)

theorem FieldData.orient (z : FieldData t p s B J K η) (D : Finset (Rot E))
    (stop : k+4 ≤ t) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧
      (q:ℝ)*clockAt t η k ≤ (tower t 26268770)⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (clockAt t η (k+5)) := by
  have hi := z.big
  have l := (z.later stop).2.2.2
  rw [clock_add] at l ⊢
  have m := z.later (by omega : k ≤ t)
  exact orient_law D (tower_big (by omega) _ (by decide)) (z.positive k)
    (orient_count z.big z.dim) l (orient_box z.big m.1 m.2.2.2)

end

/-! The exceptional space fixed by the common words controls every covariance at the preceding level. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

theorem FieldData.clock_slot (z : FieldData t p s B J K η)
    (stop : k+1 ≤ t) (hard : Rigid D (fun U => op U) (t^70405000) (η*tower t 26278770))
    (cap : Captures D id (t^70405000) (clockAt t η (k+1))
      ((tower t 26268770)⁻¹+(tower t 26268770)⁻¹) C)
    (cov : Covariance W) (fix : Fixed D id W (clockAt t η k))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 70405000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have t₀ := z.big
  have w := z.positive k
  have l := tower_pos t 26268770
  obtain ⟨a,dim,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have e : testScale t ^12 ≤ tower t 26268770 := tower_raise (by omega) (by decide) (by omega)
  obtain ⟨budget,pay⟩ := peak_budget a pos dim e w.le
  have q : Fixed D id W (testScale t ^4*clockAt t η k) :=
    fun _ hv => (fix _ hv).trans (le_mul_of_one_le_left w.le
      (one_le_pow₀ (show 1 ≤ testScale t by linarith)))
  rw [mul_comm (tower t 26268770),← pow_one (tower t 26268770),← clock_add] at budget
  have h := peak_control (C:=C) (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹)
    (δ:=3*((tower t 26268770)⁻¹+(tower t 26268770)⁻¹))
    cov q (by positivity) (by positivity) (peak_half big) budget
  refine (h ?_ x hx).trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  intro T cost moves v hv
  have sz := small_fixed hard (z.later stop).2.1
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) moves
  exact (cap.unit sz moves hv).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num)) (norm_nonneg _))

end

/-! Normalize by one plus the rank so the zero-dimensional defect is allowed. -/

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

variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}

variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem tilt_fit (big : 120000000 ≤ t) (high : t^70479000 < d)
    (small : r*t^2 ≤ d) :
    ((r:ℝ)+1)*(3/(d:ℝ))*t ≤ 1 := by
  have tp : 0 < t := by omega
  have dp : 0 < d := by omega
  have u := (Nat.pow_le_pow_right tp (by decide : 2 ≤ (70479000:ℕ))).trans high.le
  have v : 6*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.mul_le_mul_left r v
  have w : (r+1)*3*t ≤ d := by
    have z : (r+1)*3*t + (r+1)*3*t = r*(6*t)+6*t := by ring
    omega
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast w

theorem normalize_fix (h : Fixed D id (law.mean (tilted P)) δ) :
    Fixed D id (normalizedTilt law P ((finrank ℝ P:ℝ)+1)) δ := by
  intro U hu
  rw [normalizedTilt,commError_smul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (commError_nonneg _ _)
    (inv_le_one_of_one_le₀ (by simp))).trans (h _ hu)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
