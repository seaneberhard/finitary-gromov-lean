/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.PacePhaseAverage
public import PowerGap.PaceSphericalCode
public import PowerGap.PaceSpectralMinor
public import PowerGap.FrontTwentySeventhOrderInvariant

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The averaging law is supported on words within the length budget of the cover. -/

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

variable {a : ℝ}

theorem law_span (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) : j*n ≤ reachField δ a := by
  have p : 0 < a := by linarith only [big]
  apply Nat.le_floor
  rw [Nat.cast_mul,← one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ j*a*(δ*a^2)*a := by gcongr
    _ = j*(δ*a^4) := by ring
    _ ≤ 2 := bound
    _ ≤ 1*a := by linarith only [big]

theorem FieldData.short_comparison (z : FieldData t p s B J K η) (D : Finset (Rot E)) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ q ≤ reachField η (tower t 26268770) ∧
      law.Compares D η (clockAt t η 4) (clockAt t η 4) := by
  have l := z.big
  have big := tower_big (by omega : 6000001 ≤ t) 26268770 (by decide)
  have dp := z.room.2.1
  have ep := z.positive 4
  have sm := (z.later (by omega : 4 ≤ t)).2.2.2
  have tiny : η ≤ 1 := by simpa [clockAt] using (z.later (by omega : 0 ≤ t)).2.2.2
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp (orient_box z.big z.low tiny) lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  exact ⟨law,_,w,law_span big dp (orient_count z.big z.dim) hi,fix⟩

end

/-! Dimension dependence of the approximation to tensor averages. -/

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

theorem law_columns (big : 120000000 ≤ t) (dim : n ≤ t^71300000) (ord : q ≤ t^12992000)
    (ep : 0 ≤ η) : (n:ℝ)^q*(q*η) ≤ clockAt t η 4 := by
  have hi : 6000001 ≤ t := by omega
  have p := tower_pos t 26268770
  have q₀ := (dim_ceiling big (ord.trans (Nat.pow_le_pow_right (by omega)
    (by decide : (12992000:ℕ) ≤ 71300000)))).trans (tower_mono hi (by decide : 3 ≤ 26268770))
  have n₀ := (pow_le_pow_left₀ (Nat.cast_nonneg _) (dim_ceiling big dim) q).trans
    (tensor_power (c:=26268770) hi ord (by decide))
  rw [clockAt,mul_comm (q:ℝ),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul n₀ q₀ (by positivity) p.le).trans ?_) ep
  rw [← sq]
  exact pow_le_pow_right₀ (tower_one _ _) (by decide)

theorem FieldData.column_error (z : FieldData t p s B J K η)
    (e : δ ≤ clockAt t η 4) :
    2*clockAt t η 4+(1+clockAt t η 4)*δ+2*clockAt t η 4 ≤ clockAt t η 5 := by
  have b := z.big
  have l := (z.later (by omega : 4 ≤ t)).2.2.2
  have p := (z.positive 4).le
  have g := tower_big (by omega : 6000001 ≤ t) 26268770 (by decide)
  rw [show (5:ℕ)=4+1 by decide,clock_add,pow_one]
  linarith only [p, mul_le_mul_of_nonneg_left g p, mul_le_mul_of_nonneg_left e
    (show 0 ≤ 1+clockAt t η 4 by positivity),mul_le_of_le_one_right p l]

end

/-! Uniform product tests for each field rotation that fixes the captured space pointwise. -/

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

variable {law : Law E} {Q : Submodule ℝ E}

def LeftMoments (law : Law E) (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ V, Admissible Q J K V → ∀ {Ω : Type} [Fintype Ω], Fintype.card Ω ≤ k →
    ∀ z w : Ω → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ δ

theorem FieldData.test_moments (a : FieldData t p s B J K η)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (step : ReductionAt b s B J K Q t (clockAt t η 6) (tower t 26263770)⁻¹)
    (test : law.Compares (relatives s B) η (clockAt t η 4) (clockAt t η 4)) :
    LeftMoments law Q J K (t^12992000) (tower t 26258770)⁻¹ := by
  classical
  intro V v Ω _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (Ω → D)
  let c : OrthonormalBasis (Ω → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply order_invariant b a step c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  refine (productAt_fixed b c n hW (a.positive 4).le a.room.2.1.le test).trans
    (a.column_error ?_)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact law_columns a.big a.dim ord a.room.2.1.le

theorem law_accuracy (big : 120000000 ≤ t) :
    (tower t 26268770)⁻¹+(tower t 26268770)⁻¹ ≤ (tower t 26263770)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have g : 2 ≤ tower t 26263770 := le_trans (by norm_num) (tower_big b _ (by decide))
  rw [← two_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right g (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise b (by decide) (by omega)))

end

/-! The large separated set and the averaging law share one field and one exceptional space. -/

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

structure FieldDesign (t p : ℕ) (D T : Finset (Rot E)) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (law : Law E) (η : ℝ) : Prop where
  rank : finrank ℝ Q ≤ t^70405000
  field : forbidden J K Q = Q
  fix : Fixed D id Q.starProjection (clockAt t η 36)
  words : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  short : ∃ q, law.Short D q ∧ q ≤ reachField η (tower t 26268770)
  test : LeftMoments law Q J K (t^12992000) (tower t 26258770)⁻¹

variable [Finite I]

theorem FieldData.design (z : FieldData t p s B J K η) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η := by
  have h := z.big
  obtain ⟨Q,T,rk,f,fix,cap,w,a,m,q,_⟩ := z.words s (stay z.ne _) 6 (by omega)
  obtain ⟨law,n,sh,fee,test⟩ := z.short_comparison (relatives s B)
  have acc : Captures (relatives s B) id (t^70405000) (clockAt t η 6) (tower t 26263770)⁻¹ Q :=
    fun P r g x u e => (cap P r g x u e).trans (law_accuracy z.big)
  obtain ⟨b,step⟩ := z.full_removal (by omega : 6+37 ≤ t) acc (inv_nonneg.mpr (tower_pos _ _).le)
  exact ⟨T,Q,law,rk,f,fix,w,a,m,q,⟨n,sh,fee⟩,z.test_moments b step test⟩

end

/-! Rescale the fourth moment argument at a base lying between two nearby powers. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

structure RootWindow (t u : ℕ) : Prop where
  big : 6000001 ≤ u
  low : t^5061 ≤ u^100
  high : u^100 ≤ t^5062

theorem root_window (big : 120000000 ≤ t) :
    ∃ u, RootWindow t u := by
  have tp : 0 < t := by omega
  obtain ⟨u,a,b,c⟩ := Fractional.round (by decide) (by omega : 2*100+1 ≤ t)
    (Nat.pow_le_pow_right tp (by decide : 100 ≤ 5061))
  refine ⟨u,by omega,b,?_⟩
  rw [show 5062=5061+1 by decide,pow_succ' t 5061]
  exact c.trans (Nat.mul_le_mul_right _ (by omega))

end

/-! The existing moment law at the new base is a consequence of the tested range. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem RootWindow.upper (a : RootWindow t u) (tp : 0 < t)
    (fit : 5062*k ≤ 100*m) : u^k ≤ t^m := by
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul]
  exact (Nat.pow_le_pow_left a.high k).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp fit)

theorem RootWindow.lower (a : RootWindow t u)
    (fit : 100*m ≤ 5061*k) : t^m ≤ u^k := by
  have h := a.big
  have tp := Nat.pos_of_ne_zero (show t ≠ 0 by
    intro z
    have o := a.high
    rw [z,zero_pow (by decide)] at o
    exact (by positivity : 0 < u^100).not_ge o)
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul u]
  exact (Nat.pow_le_pow_right tp fit).trans (by
    rw [pow_mul t]
    exact Nat.pow_le_pow_left a.low _)

theorem RootWindow.order (a : RootWindow t u) (tp : 0 < t) (dp : 0 < d) (dim : d ≤ t^71300000) :
    Pace.Sketch.momentOrder u d ≤ t^12992000 := by
  have p := a.big
  have b : d < u^1408814 := by
    apply lt_of_le_of_lt (dim.trans (a.lower (by decide : 100*71300000 ≤ 5061*(1408813:ℕ))))
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  have h : Nat.log u d < 1408814 :=
    (Nat.log_lt_iff_lt_pow (by omega) dp.ne').mpr b
  unfold Pace.Sketch.momentOrder Pace.Sketch.powerLength
  apply a.upper tp
  omega

end

/-! Matching the measured moment range to the hypotheses of the small rotation argument. -/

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

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem RootWindow.precision (a : RootWindow t u) (tp : 0 < t) :
    tower t 26239937 ≤ tower u 518560 ∧ tower u 518560 ≤ tower t 26258770 := by
  unfold tower
  exact ⟨pow_le_pow_right₀ (by norm_num) (a.lower (by decide)),
    pow_le_pow_right₀ (by norm_num) (a.upper tp (by decide))⟩

theorem FieldDesign.moments (m : FieldDesign t p D T J K Q law η)
    (a : RootWindow t u) (tp : 0 < t) (dp : 0 < finrank ℝ E) (dim : finrank ℝ E ≤ t^71300000) :
    Pace.Sketch.MomentLaw law u Q J K := by
  intro V v Ω _ ord x y h g
  exact (m.test V ⟨v.left,v.right,v.fix⟩ (ord.trans (a.order tp dp dim)) x y h g).trans
    (inv_anti₀ (tower_pos _ _) (a.precision tp).2)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
