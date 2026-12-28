/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhEnergyTariff

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Room for the repeated doubling of bit losses in each of the two numerical cases. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem net_reserve (big : 120000000 ≤ t) (dp : 0 < d)
    (bits : d*t^27187900 ≤ H) (h : 2^n ≤ t^z)
    (length : z+1 ≤ 25985770) (fit : z+k+1 ≤ 27187900) :
    2*(2^n*(netPay t H d k+t^4)+2) ≤ H := by
  have tp : 0 < t := by omega
  have a : t*(2^n*(H/testCount t)) ≤ H := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ ?_).trans (Nat.mul_div_le H (testCount t))
    unfold testCount
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← pow_succ'];exact Nat.pow_le_pow_right tp length)
  have b : t*(2^n*(d*t^k)) ≤ H := by
    rw [show t*(2^n*(d*t^k))=d*(t*(2^n*t^k)) by ring]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp fit)).trans bits
  have c : t*(2^n*t^4) ≤ H := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans ((Nat.le_mul_of_pos_left _ dp).trans bits)
  have q : 1 ≤ t^4 := pow_pos tp _
  have w := Nat.mul_le_mul_left (2^n) q
  rw [mul_one] at w
  have e : 1 ≤ 2^n := pow_pos (by decide : 0 < (2:ℕ)) n
  have l (x : ℕ) (p : t*x ≤ H) : 16*x ≤ H :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans p
  have A := l _ a
  have B := l _ b
  have C := l _ c
  rw [netPay,mul_add (2^n),mul_add (2^n),mul_add (2^n),mul_one]
  omega

end

/-! The smaller net supplies a lower bound for both cardinalities. -/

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

omit [FiniteDimensional ℝ E] in
theorem RangePair.cards (g : RangePair D T q t n A₁ A₂) (one : 1 ∈ D) :
    0 < A₁.card ∧ 2^Nat.log 2 A₁.card ≤ A₁.card ∧ A₁.card ≤ A₂.card := by
  have h := g.small.positive ⟨1,range_one one _ _ _⟩
  have w : n ≤ expandAt t*n := Nat.le_mul_of_pos_left n (height_pos _ _)
  exact ⟨h,Nat.pow_log_le_self 2 h.ne',g.large.bound _ (g.small.sub.trans
    (range_le one w)) g.small.sep⟩

omit [FiniteDimensional ℝ E] in
theorem unpack_size {z : ℕ} (p : 2*(2^j*(k+t^4)+2) ≤ H)
    (c : 2^H ≤ 2^charges t k j*z) : 2^(H/2) ≤ z := by
  have a := charge_bound (k:=k) (t:=t) (le_refl j)
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k j+H/2 ≤ H by omega)).trans c
  rw [pow_add] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

end

/-! An almost invariant projection retains the seed trace on all short conjugates. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem projected_turn (k : commError P.starProjection Y ≤ a) (X : Rot E) :
    |tau (P.starProjection*op (Y*X*Y⁻¹))-tau (P.starProjection*op X)| ≤ a := by
  have e : tau (P.starProjection*op (Y*X*Y⁻¹)) - tau (P.starProjection*op X) =
      tau ((P.starProjection*op Y-op Y*P.starProjection)*op X*op Y⁻¹) := by
    rw [sub_mul,sub_mul,map_sub,map_mul op,map_mul op,← mul_assoc,← mul_assoc,
      mul_assoc (op Y) P.starProjection,mul_assoc (op Y),tau_comm (op Y),mul_assoc _ (op Y⁻¹) (op Y),
      ← map_mul op Y⁻¹ Y,inv_mul_cancel,map_one,mul_one]
  rw [e]
  refine (tau_bound _).trans ?_
  rw [op_right,op_right]
  exact k

theorem projected_mean [Nontrivial E] (h : A₁.Nonempty)
    (c : ∀ Y ∈ A₁, |tau (P.starProjection*op Y)-b| ≤ ε) :
    |b| ≤ ‖frame (lead P A₁)‖+ε := by
  have l := expect_le (s:=A₁) h (fun U u => (abs_le.mp (c U u)).2)
  have r := le_expect (s:=A₁) h (fun U u => (abs_le.mp (c U u)).1)
  have d : (𝔼 U ∈ A₁, tau (P.starProjection*op U)) = tau (lead P A₁) := by
    simpa only [mul_one,lead,tau_comm (rotMean A₁)] using mean_linear A₁ P.starProjection 1
  rw [expect_sub_distrib,expect_const h,d] at l r
  have j := inner_estimate (frame (lead P A₁)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp j).1],by linarith only [r,(abs_le.mp j).2]⟩

end

/-! The initial energy of any nonempty set of the chosen conjugates. -/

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

theorem seed_algebra (big : 120000000 ≤ t) (lo : k ≤ 40000000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) : invPower t (k+k+1) ≤ a^2 := by
  have g : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := invPower_gain g (by omega : k < 100000000) (by norm_num : (2:ℝ) ≤ 6000001)
  have w := invPower_gain g (by omega : k+k < k+k+1) (by norm_num : (4:ℝ) ≤ 6000001)
  rw [← invPower_mul t k k] at w
  have e : invPower t k ≤ 2*a := by linarith only [u,h,v]
  linarith only [w,pow_le_pow_left₀ (invPower_pos g _).le e 2]

theorem Shield.seed [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 70000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big lo (h.trans (projected_mean ne ?_))
  intro Y y
  obtain ⟨U,p,rfl⟩ := mem_image.mp (r y)
  have e := pow_subset_pow_right one b (in_range.mp (u p)).1
  exact projected_turn (v.fix U e) X

end

/-! The length, bit cost and number of doubling steps used for each scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Rate (b h z : ℕ) : Prop where
  room : (h+42)*8000 ≤ z*7999
  length : z+1 ≤ 25985770
  fit : z+b+1 ≤ 27187900

theorem rate_first : Rate 1200804 25979200 25984200 := by
  constructor <;> decide

theorem rate_peak : Rate 9493904 17686100 17691100 := by
  constructor <;> decide

theorem rate_long : Rate 6690004 20490000 20495000 := by
  constructor <;> decide

theorem rate_middle : Rate 16361604 10818400 10823400 := by
  constructor <;> decide

theorem odds_high (big : 6000001 ≤ t)
    (fit : n+1000 ≤ w)
    (gain : ((15999/8000)^rounds t w*invPower t n)*(1-a) ≤ a)
    (gap : invPower t 1000 < 1-a) (hi : a ≤ 1) : False := by
  have e : power t (n+1000) < (15999/8000:ℝ)^rounds t w :=
    (power_mono big fit).trans_lt (rounds_growth _ _)
  have v := mul_lt_mul e gap.le (invPower_pos big 1000) ((power_pos big (n+1000)).le.trans e.le)
  have k := mul_lt_mul_of_pos_right v (invPower_pos big n)
  have u : power t (n+1000)*invPower t 1000*invPower t n=1 := by
    rw [mul_assoc,mul_comm (invPower t 1000),invPower_mul,invPower,
      mul_inv_cancel₀ (power_pos big _).ne']
  linarith only [k,hi,gain,u]

theorem odds_lower (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((15999/8000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (15999/8000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]

end

/-! Large separated families and the alternatives after projected ascent. -/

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

def Packet (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j : ℕ) : Prop :=
  ∃ C, C ⊆ normalRange D T q (heightN t 215000*n) ∧ HSSeparated C (1/10^11) ∧
    2^(H/2) ≤ C.card ∧ invPower t j ≤ level P C

def Boost (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧
  ∀ j : ℕ, k+k+1 ≤ w+(j+2) → Packet D T P t n q H (j+3)

omit [FiniteDimensional ℝ E] in
theorem RangePair.conjugates (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t 215000*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 200000)) (by decide)
    (by decide : 200000 < 215000) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t 200000)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

end

/-! A quantitative energy increment from a well-separated set of conjugates. -/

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

theorem Platform.boost [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Boost D T P t n q (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed big one pair.small.sub sub ne lo h
  have l := (invPower_mono tp (by omega : k+k+1 ≤ 90000000)).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (rounds_length tp rate.room) rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans u,sep,unpack_size r ((a.trans b).trans y),odds_lower tp p f⟩

end

/-! The conjugate count supplies the input to the ascent with no other price. -/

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

def Amplify (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j w : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 200000*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| → Boost D T P t n q H k w

theorem Platform.amplify [Nontrivial E]
    (v : Platform D T t n (reachField η (tower t 26268770)) Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (pay : CountAt D T η t j b₀) :
    Amplify D T P t n (reachField η (tower t 26268770)) (Nat.log 2 A₁.card) j w := by
  intro X x l k lo h
  have a := v.1
  have z := a.span.trans (height_le big (by decide : 26225774 ≤ 26231270))
  have r := Nat.mul_le_mul_right n (height_le big (by decide : 200000 ≤ 240000))
  have u : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X l (range_normal one x big (r.trans z)) A₁
    (fun _ b => range_normal one (a.small.sub b) big (u.trans z)) a.small.sep
  exact v.boost big g one sym rate x lo h sub sep p

end

/-! Trace amplification at both lengths in the same range and on the same projection. -/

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

def TwoGains (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H : ℕ) : Prop :=
  Amplify D T P t n q H 12960000 17686100 ∧
  Amplify D T P t n q H 8000000 10818400

theorem FieldData.gains [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 26268770)) Q P μ A C ∧
      TwoGains (relatives s B) T P t n (reachField η (tower t 26268770)) (Nat.log 2 A.card) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,m,_,h⟩ := z.counts g old a cp b
  obtain ⟨n,P,μ,A,C,_,v⟩ := m.platform z g
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,v.amplify z.big g one sym rate_peak (m.peak_count z g cp b),
    v.amplify z.big g one sym rate_middle h⟩

theorem Amplify.excludes (g : Amplify D T P t n q H j w)
    (x : X ∈ normalRange D T q (heightN t 200000*n)) (l : LightAt X t j)
    (lo : k ≤ 40000000) (b : k+k+1+1000 ≤ w) :
    |tau (P.starProjection*op X)| < invPower t k :=
  lt_of_not_ge fun h => b.not_gt (g X x l k lo h).1

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
