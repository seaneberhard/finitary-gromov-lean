/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhPeakLight
public import PowerGap.DiscOrders
public import PowerGap.DiscGood

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Use the two initial traces on the two orders of the commutator. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

theorem grid_mixed [Nontrivial E] (s : ScalarList J K) (u : Commute J (op U))
    (x : TwoTraces J X) :
    MixedStart (startGrid J X U) true ∧ MixedStart (endGrid J X U) false := by
  refine ⟨⟨start_init s _ _,?_⟩,⟨end_init s _ _,?_⟩⟩
  · rintro (_|_|m)
    · rw [start_col,traces_first]
      exact x.1
    · exact start_bound s _ _ _ _
    exact start_bound s _ _ _ _
  rintro (_|_|m)
  · rw [end_col_norm s u,traces_first]
    exact x.1
  · rw [end_col_norm s u]
    exact x.2
  exact end_bound s _ _ _ _

theorem grid_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E)
    (s : ScalarList J K) (u : Commute J (op U)) (x : TwoTraces J X)
    (pay : (t:ℝ)^20*c ≤ (↑(t^(k+6):ℕ):ℝ))
    (ch : Charge (t^(k+6)) c (ordered (t^(k+6)) (startGrid J X U) (endGrid J X U))) :
    LightAt ⁅X,U⁆ t k := by
  have big : 6000001 ≤ t := le_trans (by decide) g.large
  have p : 12 ≤ t^(k+6) := (le_trans (by decide) big).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨ρ,a,b,e,z,d⟩ := return_scale big h₀ 1 (by decide)
  rw [Nat.cast_one,div_one] at d
  have w : WaveGrid (t^(k+6)) (t^(k+3)) (t^2) (t^k) ρ :=
    ⟨by positivity,Nat.pow_le_pow_right (by omega) (by omega),a,b,e,d⟩
  obtain ⟨A,f,o⟩ := ch
  refine w.light g (pow_add _ _ _) _ l A f pay ?_
  intro i hi
  obtain ⟨y,r⟩ := grid_mixed s u x
  exact ⟨(o i hi).1,fun v => good_signal p (start_bound s _ _) (end_bound s _ _)
    y r (start_row _ _ _) a b z (phase_norm w.size _) ((o i hi).2 v)⟩

end

/-! An explicit estimate for the exceptional mass charged to the field projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

theorem arc_bill (g : ProbeSpace t) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1) (N : ℕ) :
    (t:ℝ)^20*(144*arcDebit (t^2) N ε) ≤ N := by
  have a : (921600000000:ℝ) ≤ t := by exact_mod_cast (le_trans (by decide) g.large : 921600000000 ≤ t)
  have b : (↑(t^2:ℕ):ℝ)+1 ≤ 2*(t:ℝ)^2 := by
    rw [Nat.cast_pow]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ t by linarith only [a]) (n := 2)]
  have r : (144*4*2*100000000:ℝ)*(t:ℝ)^20*((↑(t^2:ℕ):ℝ)+1)^3 ≤ (t:ℝ)^27 := by
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3)
      (show (0:ℝ) ≤ (144*4*2*100000000:ℝ)*(t:ℝ)^20 by positivity)
    refine u.trans ?_
    linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ (t:ℝ)^26 by positivity)]
  rw [arcDebit,firstRate,tol]
  linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right r p).trans e)
    (Nat.cast_nonneg (α := ℝ) N)]

theorem arc_light [Nontrivial E] (g : ProbeSpace t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E) (s : ScalarList J K)
    (x : Commute J (op X)) (u : Commute J (op U)) (a : TwoTraces J X)
    (b : ‖R‖ ≤ 1) (f : Thin (1-R) ε) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1)
    (v : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (op X) (adjoint (op X)) U)
    (w : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (adjoint (op X)) (op X) U⁻¹)
    (z : η ≤ tol) :
    LightAt ⁅X,U⁆ t k := by
  have i : ‖adjoint (op X)‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  have y := commute_adj x (scalar_skew (scalar_cases s).1)
  exact grid_light g h₀ l s u a (arc_bill g p e _)
    (orders_cost (wave_room (by omega)) b f p s (norm_op _) i x y u v w z)

end

/-! Choose an integer window for the long projected rows. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.window (a : Adjusted t d u) :
    ∃ h : ℕ, h ≤ 500000 ∧ t^12960006 ≤ u^h ∧ 10*u^h+17 ≤ Pace.Sketch.momentOrder u d := by
  have b := a.big
  have v := a.huge
  have y := Nat.lt_pow_succ_log_self (by omega : 1 < u) (t^12960006)
  refine ⟨_,?_,y.le,?_⟩
  · have e : t^12960006 < u^500000 :=
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 12960006 < 12960007)).trans_le
        (a.down (by decide))
    have w := Nat.log_lt_of_lt_pow (show t^12960006 ≠ 0 by positivity) e
    omega
  have q : u^(Nat.log u (t^12960006)+1) ≤ t^12960038 := by
    rw [pow_succ]
    have f : u ≤ t^32 := by simpa only [pow_one] using (a.up (by decide : 128*1 ≤ 4*32))
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) f).trans_eq (pow_add _ _ _).symm
  have w : 0 < t^12960038 := by positivity
  have z := Nat.mul_le_mul_right (t^12960038) (show 27 ≤ t by omega)
  rw [← pow_succ'] at z
  change 27*t^12960038 ≤ t^12960039 at z
  exact le_trans (by omega : 10*u^(Nat.log u (t^12960006)+1)+17 ≤ t^12960039)
    ((Nat.pow_le_pow_right (by omega) (by decide : 12960039 ≤ 12975000)).trans a.order_low)

end

/-! A projected pair of long row estimates in the symmetrized law. -/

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

theorem FieldDesign.long_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (y : Sketch.Shield Q (units4 J K) A₀ ε) {h : ℕ} (l : h ≤ 500000)
    (j : 10*u^h+17 ≤ Pace.Sketch.momentOrder u (finrank ℝ E)) :
    (symLaw law).mean (scaledErrors u h 300000 (screen A₀ (units4 J K)) M N) ≤ 1/2 := by
  have pu := a.huge
  have i : power u 2300000 ≤ dR E := Nat.cast_le.mpr
    ((Nat.pow_le_pow_right (by omega) a.floor_log).trans (Nat.pow_log_le_self _ a.dim_pos.ne'))
  have b : power u 1600000 ≤ dR E := (Nat.cast_le.mpr (Nat.pow_le_pow_right
    (by omega : 0 < u) (by decide : 1600000 ≤ 2300000))).trans i
  have f := rank_discount (j := 0) (s := 1600000) a.huge i
    (show (0:ℝ) ≤ power u 0 by simp [power]) le_rfl (by decide)
  exact Pace.Sketch.joined_scaled a.huge a.dim (m.adjusted a).sym (Pace.Sketch.reversible_sym _) s ⟨y.bound,y.zero,y.trace⟩ x z j i b f (by omega)

end

/-! Reserve the mean error as a small fraction of the squared trace. -/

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

theorem row_price (a : Adjusted t (finrank ℝ E) u) {h : ℕ}
    {R : Fin 4 → E →L[ℝ] E}
    (g : μ.mean (scaledErrors u h 300000 R M N) ≤ 1/2) :
    μ.mean (scaledErrors u h 2 R M N) ≤ (power t 15500000)⁻¹ := by
  have f := a.big
  have q : power t 15500000 ≤ (power u 299998)^2 := by
    rw [sq,power_mul]
    exact Nat.cast_le.mpr (a.down (by decide))
  have v : 0 < power t 15500000 := power_pos (by omega) _
  rw [← one_div]
  refine le_trans ?_ (one_div_le_one_div_of_le v q)
  apply (le_div_iff₀' (v.trans_le q)).mpr
  unfold scaledErrors at g ⊢
  rw [weighted_mean] at g ⊢
  rw [← mul_assoc,← mul_assoc,← mul_pow,power_mul]
  exact g.trans (by norm_num)

end

/-! Reading the projected rows at the admissible length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}

variable {u : ℕ} {Q : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem thin_price (g : ProbeSpace t) (b : t^70479000 < finrank ℝ E)
    (f : finrank ℝ Q ≤ t^70405000) : (t:ℝ)^27*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
  have l : 4 ≤ t := le_trans (by decide) g.large
  have d : 0 < dR E := by unfold dR;exact_mod_cast (show 0 < finrank ℝ E by omega)
  rw [← mul_assoc,← div_eq_mul_inv,div_le_one d]
  unfold dR
  exact_mod_cast calc
    t^27*(4*finrank ℝ Q) ≤ t^27*(t^1*t^70405000) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simpa using l) f)
    _ ≤ finrank ℝ E := by
      rw [← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by decide)).trans b.le

theorem long_light [Nontrivial E] (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u)
    (b : t^70479000 < finrank ℝ E) (f : finrank ℝ Q ≤ t^70405000)
    (z : Sketch.Shield Q (units4 J K) R (4*dR Q*(dR E)⁻¹))
    (s : ScalarList J K) (x : Commute J (op X)) (u₁ : Commute J (op U))
    (i : TwoTraces J X) (l : t^12960006 ≤ u^h)
    (w : scaledErrors u h 2 (screen R (units4 J K)) (op X) (adjoint (op X)) U ≤ 1) :
    LightAt ⁅X,U⁆ t 12960000 := by
  have p := a.big
  obtain ⟨c,d⟩ := read_errors a.huge w
  have e : (power u 2)⁻¹ ≤ tol := by unfold tol;linarith only [a.tight]
  exact arc_light g (by omega) ((Nat.pow_le_pow_right (by omega) (by decide)).trans b.le)
    s x u₁ i z.bound z.trace (mul_nonneg (mul_nonneg (by norm_num) (dR_nonneg Q))
      (inv_nonneg.mpr dR_pos.le)) (thin_price g b f)
    (fun _ j v => c.partial (j.trans l) v l)
    (fun _ j v => d.partial (j.trans l) v l) e

end

/-! For all but a small charge, a commutator has light bands at the long scale. -/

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

open scoped commutatorElement

theorem FieldDesign.arc [Nontrivial E] (m : FieldDesign t p D T J K Q law η)
    (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u) (high : t^70479000 < finrank ℝ E)
    (s : ScalarList J K) (x : Commute J (op X)) (b : TwoTraces J X) :
    ∃ F : Rot E → ℝ, (∀ U, 0 ≤ F U) ∧ (symLaw law).mean F ≤ (power t 15500000)⁻¹ ∧
      ∀ U, Commute J (op U) → F U ≤ 1 → LightAt ⁅X,U⁆ t 12960000 := by
  obtain ⟨h,c,d,e⟩ := a.window
  obtain ⟨R,v⟩ := Sketch.shield Q (units4 J K)
  have z := m.long_rows a s (norm_op X) (show ‖adjoint (op X)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) v c e
  exact ⟨_,fun _ => scaledErrors_nonneg a.huge _ _,row_price a z,
    fun _ y w => long_light g a high m.rank v s x y b d w⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
