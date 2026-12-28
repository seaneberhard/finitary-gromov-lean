/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtySixthRemoval
public import PowerGap.FrontSievePhaseWindow

/-! FrontThirtySixthGridDepth -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Changing the two bases of a packing estimate while retaining room for the next fine net. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem round_grid (big : 120000000 ≤ t) (lg : t ≤ m)
    (pd : 0 < D) (sd : D ≤ 6000000) (low : m^D ≤ t^n) :
    ∃ y : ℕ, m ≤ y ∧ t^n ≤ y^D ∧ y^D ≤ t^(n+1) := by
  obtain ⟨y,r,a,b⟩ := Fractional.round pd (by omega : 2*D+1 ≤ m) low
  refine ⟨y,r,a,?_⟩
  rw [pow_succ']
  exact b.trans (Nat.mul_le_mul_right _ (by omega))

theorem grid_lower (pos : 0 < t) (pd : 0 < D) (l : y^D ≤ t^n)
    (v : n*w ≤ D*x) : y^w ≤ t^x := by
  apply (Nat.pow_le_pow_iff_left pd.ne').mp
  rw [← pow_mul,← pow_mul,mul_comm w,mul_comm x,pow_mul y]
  exact (Nat.pow_le_pow_left l w).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right pos v))

theorem cover_weaken (cp : CoveredProducts p d (2^G) H)
    (pp : 0 < p) (len : p ≤ q) (dim : n ≤ d) (cheap : G ≤ A)
    (budget : U ≤ H) : CoveredProducts q n (2^A) U := by
  intro E _ _ _ _ W B d' h sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) cheap)
  refine cp W B (d'.trans dim) (h.trans (Nat.pow_le_pow_right (by decide) budget)) sep ?_
  intro X hx
  obtain ⟨Y,l,e⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,l,e.trans (precision_shrink pp len)⟩

def GridCovers (t n A : ℕ) :=
  ∀ i : ℕ, CoveredProducts (2^(t^26924780)) n (2^(t^(A+4*i))) (t^(A+4*(i+1)+2))

end

/-! An explicit four-unit step in the power exponent for the price array. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem price_array (big : 120000000 ≤ t) (pd : 0 < D) (sd : D ≤ 6000000)
    (pz : 0 < z) (sz : z ≤ 6000000) (edge : z+4 ≤ r) (top : r ≤ 6000000)
    (floor : 53000000 ≤ A)
    (given : ∀ y ≥ t, ∀ u ≥ y, CoveredProducts (2^(y^w)) (y^D) (2^(u^z)) (u^r))
    (lower : D ≤ x) (time : (x+1)*w ≤ D*26924780)
    (cost : (x+1)*r ≤ D*A) (dim : n ≤ t^x) : GridCovers t n A := by
  have tp : 0 < t := by omega
  obtain ⟨y,ty,lo,hi⟩ := round_grid big le_rfl pd sd (Nat.pow_le_pow_right tp lower)
  have len := grid_lower tp pd hi time
  have high := grid_lower tp pd hi cost
  intro i E _ _ _ _ W B
  have e : y^r ≤ t^(A+4*(i+1)+2) := high.trans (Nat.pow_le_pow_right tp (by omega))
  obtain ⟨u,yu,base,last⟩ := round_grid big ty (by omega) top e
  have k : (A+4*(i+1)+2+1)*z ≤ r*(A+4*i) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ edge)
    rw [add_mul z,mul_comm z,show A+4*(i+1)+2+1 = (A+4*i)+7 by omega,add_mul]
    omega
  exact cover_weaken (given y ty u yu) (by positivity)
    (Nat.pow_le_pow_right (by decide) len) (dim.trans lo) (grid_lower tp (by omega) last k) base W B

end

/-! Two independent ways to pay for the restrictions in a spectral block. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Earlier.grid (given : Earlier H) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 2999941 ≤ x) (time : (x+1)*1013300 ≤ 2999941*26924780)
    (cost : (x+1)*5014624 ≤ 2999941*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 5014584) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

theorem Prior.grid (given : Prior H 1111112 4111134) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 3000000 ≤ x) (time : (x+1)*1111112 ≤ 3000000*26924780)
    (cost : (x+1)*4111138 ≤ 3000000*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 4111134) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

end

/-! A sufficiently large scale pays every fixed power of a logarithm. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

open Filter
theorem poly_log_cutoff (r : ℕ) :
    ∃ C : ℕ, ∀ t ≥ C, 10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^r ≤ t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  refine ⟨2^(max v (10^160)),?_⟩
  intro t ht
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) tp.ne').mpr ht
  obtain ⟨a,b⟩ := max_le_iff.mp lg
  refine ⟨b,le_trans ?_ (Nat.pow_log_le_self 2 tp.ne')⟩
  have v₁ : ((Nat.log 2 t:ℕ):ℝ)^r / 2^(Nat.log 2 t) < 1 := hv _ a
  rw [div_lt_one (by positivity)] at v₁
  exact_mod_cast v₁.le

def ProbeSpace (t : ℕ) : Prop :=
  10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^(3*(2*10^49)) ≤ t

theorem probe_cutoff : ∃ C : ℕ, ∀ t ≥ C, ProbeSpace t :=
  poly_log_cutoff (3*(2*10^49))

end

/-! A dyadic degree and an explicit number of probes, with a small total loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def probeBits (l : ℕ) := 10^110*l^2

theorem probe_degree (s : ProbeSpace t)
    (dim : d ≤ t^74767000) :
    ∃ e, d^2 ≤ 2^(2^e) ∧ (2*probeBits (2^e))^(2*10^49) ≤ t := by
  let q := Nat.log 2 t
  have h : 10^160 ≤ q := s.1
  have qp : q ≠ 0 := by omega
  let e := Nat.log 2 q+30
  have ell : (q+1)*149534000 ≤ 2^e := by
    have a : q+1 ≤ 2^(Nat.log 2 q+1) := Nat.lt_pow_succ_log_self (by decide) q
    rw [show e = Nat.log 2 q+1+29 from rfl,pow_add _ _ 29]
    exact Nat.mul_le_mul a (by decide)
  have up : 2^e ≤ q*2^30 := by
    rw [show e = Nat.log 2 q+30 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 qp)
  refine ⟨e,?_,?_⟩
  · have u := dim.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
      (by decide : 1<2) t).le _)
    refine (Nat.pow_le_pow_left u 2).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ell
  apply le_trans _ s.2
  change _ ≤ q^(3*(2*10^49))
  rw [pow_mul q]
  apply Nat.pow_le_pow_left
  unfold probeBits
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2))).trans ?_
  rw [mul_pow]
  nlinarith only [Nat.mul_le_mul_left (q^2) h]

end

/-! The phase depth and the logarithmic grid precision fit. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem probe_depth (e : ℕ) (h : (2*probeBits (2^e))^(2*10^49) ≤ t) :
    10^49*(1+4*(2^e+6)) ≤ t := by
  have a := (Nat.le_self_pow (by decide : 2*10^49 ≠ (0:ℕ)) _).trans h
  unfold probeBits at a
  have b := Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (2^e)
  have s : 0 < (2:ℕ)^e := by positivity
  omega

theorem probe_enough (l : ℕ) :
    128*(l:ℝ)^2 ≤ probeBits l*(1/10^52:ℝ)^2 := by
  unfold probeBits
  push_cast
  linarith only [sq_nonneg (l:ℝ)]

theorem probe_pulse : (2*Growth.Sieve.Phases.pulse 6)^2 ≤ (1/10^24:ℝ) := by
  norm_num [Growth.Sieve.Phases.pulse]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthLineScalar -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Choose enough local directions to exceed the given covering budget. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem pulse_ranks {w : ℕ} (big : 120000000 ≤ t) (dim : t^74649000 ≤ d)
    (rk : w ≤ t^74575000) :
    12*(w+20) < d ∧ 4*w+8+8*t^63000000 ≤ d ∧ 2*t^125600000 ≤ (t^63000000)^2 := by
  have tp : 0 < t := by omega
  have e := Nat.pow_le_pow_right tp (by decide : (63000000:ℕ) ≤ 74575000)
  have a : 1000*t^74575000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ t)).trans
      ((pow_succ' t 74575000).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans dim))
  have g : 0 < t^74575000 := by positivity
  refine ⟨by omega,by omega,?_⟩
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t 125600000).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem root_coeff (big : 120000000 ≤ t) (dim : d ≤ t^74767000) :
    32 ≤ power t 400000000 ∧
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 400000000)^2 ∧
    16*(d:ℝ)^2 < (power t 400000000)^5 := by
  have h : 6000001 ≤ t := by omega
  have a : (d:ℝ) ≤ power t 74767000 := Nat.cast_le.mpr dim
  have z := power_pos h 74767000
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [power_pow] at b
  have e : (d:ℝ)^2+1 ≤ power t 150000000 := by
    linarith only [b,power_one h (74767000*2),power_gain h (by decide : 74767000*2 < (150000000:ℕ))
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have f := pow_le_pow_left₀ (by positivity) e 4
  rw [power_pow] at f
  have g : 52*((d:ℝ)^2+1)^4+2 ≤ power t 610000000 := by
    linarith only [f,power_one h (150000000*4),power_gain h
      (by decide : 150000000*4 < (610000000:ℕ)) (by norm_num : (54:ℝ) ≤ 6000001)]
  have w := mul_le_mul a g (by positivity) z.le
  rw [power_mul] at w
  rw [power_pow,power_pow]
  refine ⟨?_,?_,?_⟩
  · linarith only [power_one h 1,power_gain h (by decide : 1 < (400000000:ℕ))
      (by norm_num : (32:ℝ) ≤ 6000001)]
  · linarith only [w,power_pos h (74767000+610000000),power_gain h
      (by decide : 74767000+610000000 < (400000000:ℕ)*2) (by norm_num : (2:ℝ) ≤ 6000001)]
  · linarith only [b,power_pos h (74767000*2),power_gain h
      (by decide : 74767000*2 < (400000000:ℕ)*5) (by norm_num : (17:ℝ) ≤ 6000001)]

end

/-! The precision cost of the fourth moment and the covering balls. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem noise_floor (big : 120000000 ≤ t) {x b : ℝ}
    (s : x ≤ tower t 26942780) (c : tower t 26943447 ≤ b)
    (m : ℕ) (small : m ≤ 6) :
    x*b⁻¹ ≤ ((tower t 26942780)⁻¹)^m := by
  have p := tower_pos t 26942780
  have q := (tower_pos t 26943447).trans_le c
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ q (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right s (pow_nonneg p.le m)).trans
    ((pow_succ' _ m).symm.le.trans ((tower_raise (by omega) (by decide) (by omega)).trans c))

theorem pulse_noise (big : 120000000 ≤ t) (a : RootWindow t u) (dim : d ≤ t^74767000) :
    2*(10*(tower t 26972280)⁻¹) ≤ ((tower t 26942780)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower u 518560)⁻¹ ≤ ((tower t 26942780)⁻¹)^6 ∧
    (d:ℝ)^8*(tower u 518560)⁻¹ ≤ ((tower t 26942780)⁻¹)^3 := by
  have h : 6000001 ≤ t := by omega
  have b : 8 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have l := (a.precision (by omega)).1
  have g := dim_ceiling big dim
  rw [← mul_assoc]
  refine ⟨noise_floor big ?_ (tower_mono h (by decide)) 6 le_rfl,
    noise_floor big ?_ l 6 le_rfl,noise_floor big ?_ l 3 (by decide)⟩
  · exact le_trans (by norm_num) (tower_big h _ (by decide))
  · exact (mul_le_mul b (pow_le_pow_left₀ (by positivity) g 6)
      (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 6).symm.le.trans (tower_raise h (by decide) (by omega)))
  exact (pow_le_pow_left₀ (by positivity) g 8).trans (tower_raise h (by decide) (by omega))

theorem pulse_size (big : 120000000 ≤ t) :
    (4*((t^125600000*2:ℕ):ℝ)^2)^2 * (tower t 10)⁻¹ ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have d : t^125600000*2 ≤ t^125600001 := by
    rw [pow_succ t 125600000]
    exact Nat.mul_le_mul_left _ (by omega)
  have k : 125600001 ≤ t^2 := ((by omega : 125600001 ≤ 2*t).trans ((Nat.mul_le_mul_right t (by omega : 2 ≤ t)).trans_eq (sq t).symm))
  have p : 4 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have v := poly_under big d k (by decide : 3 ≤ 3)
  rw [← div_eq_mul_inv,div_le_one (tower_pos _ _)]
  have x := (mul_le_mul p (pow_le_pow_left₀ (by positivity) v 2) (by positivity)
    (tower_pos _ _).le).trans_eq (pow_succ' _ 2).symm
  refine (pow_le_pow_left₀ (by positivity) x 2).trans ?_
  rw [← pow_mul]
  exact tower_raise h (by decide) (by omega)

end

/-! Use the actual law and dimension to supply the small rotation argument. -/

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

theorem FieldDesign.pulse_data (m : FieldDesign t p D T J K Q law η)
    (z : FieldData t p s B J K η) (a : RootWindow t u) :
    Pace.Sketch.PulseData law u Q J K (power t 400000000) := by
  have b := a.big
  have g : 4 ≤ Pace.Sketch.momentOrder u (finrank ℝ E) :=
    (show 4 ≤ u by omega).trans ((le_self_pow₀ (by omega) (by decide : 65 ≠ 0)).trans
      (Pace.Sketch.moment_order_base b _))
  have o := root_coeff z.big z.dim
  exact ⟨z.units,m.moments a z.room.1 ((Nat.zero_le _).trans_lt z.high) z.dim,g,
    (pulse_ranks z.big z.high.le m.rank).1,o.1,o.2.1⟩

theorem FieldDesign.pulse_cut (m : FieldDesign t p D T J K Q law η)
    (z : FieldData t p s B J K η) (a : RootWindow t u) :
    Pace.Sketch.PulseCut u (finrank ℝ E) (finrank ℝ Q) (t^10) (t^125600000) 2 (t^63000000)
      (power t 400000000) (tower t 26942780)⁻¹ (tower t 10)⁻¹ (10*(tower t 26972280)⁻¹) := by
  have g := z.big
  have b : 6000001 ≤ t := by omega
  obtain ⟨x,y,f⟩ := pulse_noise g a z.dim
  obtain ⟨_,l,h⟩ := pulse_ranks g z.high.le m.rank
  exact ⟨inv_pos.mpr (tower_pos _ _),inv_anti₀ (tower_pos _ _) (tower_mono b (by decide)),
    inv_le_one_of_one_le₀ (tower_one _ _),(mul_inv_cancel₀ (tower_pos t 10).ne').symm.le,
    mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le),x,y,f,(root_coeff g z.dim).2.2,
    pulse_size g,l,h⟩

end

/-! The chosen digit count and word length fit the whole cover. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def reachLong (t : ℕ) (η : ℝ) : ℕ := 2^(t^26943447)*reachField η (tower t 26972280)

theorem pulse_span (big : 120000000 ≤ t) :
    3*(16^(t^10+1)*reachLong t a)*(t^125600000*2) ≤
      2^(t^26972280)*reachField a (tower t 26972280) := by
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have p₀ : 3 ≤ (2:ℕ)^(t^26943447) := by
    exact (by decide : 3 ≤ (2:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) ((by omega : 2 ≤ t).trans
      (Nat.le_self_pow (by decide) t)))
  have p₁ : 16^(t^10+1) ≤ (2:ℕ)^(t^26943447) := by
    rw [show (16:ℕ)=2^4 by decide,← pow_mul]
    have y : 0 < t^10 := by positivity
    have e := Nat.mul_le_mul_right (t^10) (by omega : 8 ≤ t)
    rw [← pow_succ'] at e
    change 8*t^10 ≤ t^11 at e
    exact Nat.pow_le_pow_right (by decide) ((by omega : 4*(t^10+1) ≤ t^11).trans
      (Nat.pow_le_pow_right tp (by decide)))
  have p₂ : t^125600000*2 ≤ (2:ℕ)^(t^26943447) := by
    have d := (Nat.mul_le_mul_left (t^125600000) (by omega : 2 ≤ t)).trans_eq
      (pow_succ _ _).symm
    have l := poly_under big d (((by omega : 125600001 ≤ 2*t).trans ((Nat.mul_le_mul_right t (by omega : 2 ≤ t)).trans_eq (sq t).symm))) (by decide : 3 ≤ 26943447)
    unfold tower at l
    exact_mod_cast l
  unfold reachLong
  refine (Nat.mul_le_mul (Nat.mul_le_mul p₀ (Nat.mul_le_mul_right _ p₁)) p₂).trans ?_
  have v := tower_raise h (by decide : 26943447 < 26972280) (by omega : 4 ≤ t)
  unfold tower at v
  have w : ((2:ℕ)^(t^26943447))^4 ≤ 2^(t^26972280) := by exact_mod_cast v
  apply le_trans _ (Nat.mul_le_mul_right _ w)
  exact le_of_eq (by ring)

end

/-! The original long cover controls products of conjugate differences. -/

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

theorem FieldDesign.atom (m : FieldDesign t p D T J K Q law η) (one : 1 ∈ D)
    {a : Mark E} (h : a ∈ law.atoms) : a.2 ∈ D^reachField η (tower t 26972280) := by
  obtain ⟨q,short,le⟩ := m.short
  obtain ⟨k,w⟩ := mem_marks.mp (short h)
  exact pow_subset_pow_right one (k.trans le) w

theorem FieldData.pulse_pack (z : FieldData t p s B J K η) :
    SmallPacking ((relatives s B)^(3*(16^(t^10+1)*reachLong t η)))
      (t^125600000) 2 (10*(tower t 26972280)⁻¹) := by
  intro S sub apart
  rw [← pow_mul] at sub
  obtain ⟨C,size,c⟩ := z.cover
  have cover (X) (h : X ∈ S) := c X
    (pow_subset_pow_right (rel_one z.ne) (pulse_span z.big) (sub h))
  choose! f m r using cover
  have e : S.card ≤ C.card := by
    refine card_le_card_of_injOn f (fun a ha => m a ha) ?_
    intro U hU V hV eq
    by_contra ne
    have d := norm_sub_le_norm_sub_add_norm_sub (op U) (f U) (op V)
    rw [norm_sub_rev (f U) (op V),eq] at d
    have g := r U hU
    rw [eq] at g
    exact (apart U hU V hV ne).not_ge (d.trans (by linarith only [g,r V hV]))
  have b := z.big
  exact (e.trans size).trans_lt (Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega) (by decide)))

end

/-! Nearly trivial words have small off-line columns on the complement of the exceptional space. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

theorem FieldDesign.off_line (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (mem : X ∈ (relatives s B)^reachLong t η)
    (lo : (tower t 26942780)⁻¹ ≤ ‖offset X‖)
    (hi : ‖offset X‖ ≤ invPower t 3000000000) :
    GoodColumns J K Q (offset X) (invPower t 200000000*‖offset X‖) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp ((Nat.zero_le _).trans_lt z.high)
  have l := z.big
  have b : 6000001 ≤ t := by omega
  obtain ⟨u,w⟩ := root_window l
  have f := m.pulse_data z w
  have h : ‖offset X‖ ≤ 1/4 := hi.trans
    ((invPower_tiny b (by decide)).trans (by norm_num))
  have price : (power t 400000000)^5*‖offset X‖ ≤ (invPower t 200000000)^4 := by
    rw [power_pow,invPower_pow]
    exact (mul_le_mul_of_nonneg_left hi (power_pos b _).le).trans (power_inv_bound b (by decide))
  refine f.control (m.pulse_cut z w) (rel_one z.ne) (relatives_inv s B) z.pulse_pack
    ?_ mem lo h price (invPower_pos b _).le
  exact fun a ha => pow_subset_pow_right (rel_one z.ne)
    (Nat.le_mul_of_pos_left _ (show 0 < (2:ℕ)^(t^26943447) by positivity)) (m.atom (rel_one z.ne) ha)

theorem FieldDesign.off_difference (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (mem : X⁻¹*Y ∈ (relatives s B)^reachLong t η)
    (lo : (tower t 26942780)⁻¹ ≤ ‖op Y-op X‖)
    (x : ‖offset X‖ ≤ invPower t 3000000001)
    (y : ‖offset Y‖ ≤ invPower t 3000000001) :
    GoodColumns J K Q (op Y-op X) (2*invPower t 200000000*‖op Y-op X‖) ∧
    GoodColumns J K Q (adjoint (op Y-op X)) (2*invPower t 200000000*‖op Y-op X‖) := by
  have l := z.big
  have b : 6000001 ≤ t := by omega
  have a := invPower_mono b (by decide : (200000000:ℕ) ≤ 3000000001)
  have h : ‖op Y-op X‖ ≤ invPower t 3000000000 := by
    rw [← sub_sub_sub_cancel_right (op Y) (op X) 1]
    exact (norm_sub_le _ _).trans ((add_le_add y x).trans
      ((two_mul _).symm.le.trans (invPower_gain b (by decide) (by norm_num))))
  rw [← relative_norm] at lo h
  exact (m.off_line z mem lo h).unbase (x.trans a) (y.trans a)

end

/-! Testing a field line by an isometric scalar and transporting the test to other lines. -/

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

def LineScalar (J K M : E →L[ℝ] E) : Prop :=
  ∃ a b c d : ℝ, M = a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.line (h : LineScalar J K M) (x : E) : M x ∈ fieldLine J K x := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨u,v,w,s⟩ := (fieldLine_le (x:=x) (J:=J) (K:=K)).mp le_rfl
  simp only [add_apply,smul_apply]
  exact add_mem (add_mem (add_mem (smul_mem _ _ u) (smul_mem _ _ v)) (smul_mem _ _ w))
    (smul_mem _ _ s)

omit [FiniteDimensional ℝ E] in
theorem LineScalar.comm (h : LineScalar J K M)
    (j : J*op X = op X*J) (k : K*op X = op X*K) : M*op X = op X*M := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have e : J*K*op X = op X*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  rw [add_mul,add_mul,add_mul,mul_add,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,j,k,e]

theorem line_scalar (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ 1 := by
  obtain ⟨l,u,r,v,rfl⟩ := mem_sup.mp h
  obtain ⟨i,h₁,j,h₂,rfl⟩ := mem_sup.mp u
  obtain ⟨k,h₃,g,h₄,rfl⟩ := mem_sup.mp v
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h₃
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₄
  let M := a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)
  have w : M x = a • x + b • J x + (c • K x + d • J (K x)) := by
    rw [← add_assoc]
    rfl
  refine ⟨M,⟨a,b,c,d,rfl⟩,w,?_⟩
  rw [← w] at m
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  rw [m,one_pow] at id
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id,one_mul]
  exact opNorm_le_bound _ zero_le_one fun z => by simp

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthQuietStep -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Homogeneous off-line bounds for the polarization test. -/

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
theorem scaled_line (J K : E →L[ℝ] E) (x : E) (c : ℝ) :
    fieldLine J K (c • x) ≤ fieldLine J K x := by
  obtain ⟨a,b,d,e⟩ := (fieldLine_le (J:=J) (K:=K) (x:=x)).mp le_rfl
  rw [fieldLine_le,map_smul,map_smul,map_smul]
  exact ⟨smul_mem _ _ a,smul_mem _ _ b,smul_mem _ _ d,smul_mem _ _ e⟩

theorem off_bound (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (h : fieldLine J K x ≤ Qᗮ) (w : y ∈ (fieldLine J K x)ᗮ)
    (u : ‖x‖ ≤ 2) (v : ‖y‖ ≤ 2) :
    |⟪A₀ x,y⟫| ≤ 4*a := by
  by_cases z : x = 0
  · rw [z,map_zero,inner_zero_left,abs_zero]
    positivity
  have d := norm_pos_iff.mpr z
  have m := scaled_line J K x ‖x‖⁻¹
  have l : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  have r := (abs_real_inner_le_norm (offLine J K A₀ (‖x‖⁻¹ • x)) y).trans
    (mul_le_mul (c _ (m.trans h) l) v (norm_nonneg _) p)
  rw [offLine,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (orthogonal_le m w),map_smul,real_inner_smul_left,
    abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d] at r
  exact r.trans ((mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ a*2)).trans_eq (by ring))

end

/-! Comparing the diagonal tests of two mutually perpendicular field lines. -/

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

theorem polar_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) (w : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 4*a := by
  have u := field_orthogonal s (field_swap_perp s (n.trans m.symm) w)
  have b (z : E) (v : z ∈ Qᗮ) : fieldLine J K z ≤ Qᗮ :=
    field_free s (by rwa [f])
  have t : ‖x+y‖ ≤ 2 := (norm_add_le x y).trans (by rw [n,m];norm_num)
  have d : ‖x-y‖ ≤ 2 := (norm_sub_le x y).trans (by rw [n,m];norm_num)
  have e (z : E) (w : ‖z‖ ≤ 2) : ‖M z‖ ≤ 2 :=
    (M.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg z) r).trans w)
  have i := off_bound p c (b _ (Qᗮ.sub_mem h g)) (u (l.line _)) d (e _ t)
  have j := off_bound p c (b _ (Qᗮ.add_mem h g)) (perp_symmetry u (l.line _)) t (e _ d)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    abs_le] at i j
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end

/-! A common orthogonal test line compares arbitrary good diagonal coefficients. -/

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

theorem line_compare (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 8*a := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have r₀ : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have r₁ := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  have k : u ∈ Qᗮ := orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d
  have z : u ∈ Pᗮ := orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d
  have i := polar_test s f p c l r k h e n
    (field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) z))
  have j := polar_test s f p c l r k g e m
    (field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) z))
  rw [abs_le] at i j ⊢
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end

/-! Using a vanishing twisted trace to recover the common diagonal value. -/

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

theorem gate_total {f : Fin n → ℝ} (g : Finset (Fin n))
    (cnt : 0 < g.card) (e : ∑ i, f i = 0)
    (u : ∀ i, |(if i ∈ g then b else 0)-f i| ≤ a) :
    |b| ≤ (n:ℝ)*a := by
  have v := (abs_sum_le_sum_abs (fun i => (if i ∈ g then b else 0)-f i) univ).trans
    (sum_le_sum (s:=univ) fun i _ => u i)
  rw [sum_sub_distrib,e,sub_zero,← sum_filter] at v
  have h : univ.filter (fun i => i ∈ g) = g := by ext i; simp
  rw [h,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact (le_mul_of_one_le_left (abs_nonneg b) (by exact_mod_cast cnt : (1:ℝ) ≤ g.card)).trans v

omit [FiniteDimensional ℝ E] in
theorem in_field_space (f : forbidden J K Q = Q) (h : x ∈ Q) (l : LineScalar J K M) :
    M x ∈ Q := by
  suffices w : fieldLine J K x ≤ forbidden J K Q from f ▸ w (l.line x)
  have a : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
  have b : Q.map J.toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_left
  have c : Q.map K.toLinearMap ≤ forbidden J K Q := le_trans le_sup_left le_sup_right
  have d : Q.map (J*K).toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_right
  exact fieldLine_le.mpr ⟨a h,b ⟨x,h,rfl⟩,c ⟨x,h,rfl⟩,d ⟨x,h,rfl⟩⟩

end

/-! Combining polarization with all scalar twists of the trace. -/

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

open Sketch.CutGram

def SmallCorner (Q : Submodule ℝ E) (A : E →L[ℝ] E) (b : ℝ) :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |⟪A x,y⟫| ≤ b

def TwistZero (J K A : E →L[ℝ] E) :=
  ∀ M, LineScalar J K M → realTr (adjoint M*A) = 0

theorem line_trace (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    |⟪A₀ x,M x⟫| ≤ dR E*(8*a+b) := by
  obtain ⟨e,g,w⟩ := align Q
  have y : 0 < g.card := by
    by_contra! z
    have k := w.count
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero z),compl_empty,card_univ,Fintype.card_fin] at k
    omega
  have t := tr M l
  rw [realTr_basis e] at t
  apply gate_total g y t
  intro i
  change |(if i ∈ g then ⟪A₀ x,M x⟫ else 0)-⟪(adjoint M) (A₀ (e i)),e i⟫| ≤ _
  rw [adjoint_inner_left]
  have k := e.orthonormal.norm_eq_one i
  split
  next u => exact (line_compare s f dim p c l r h (w.left i u) n k).trans (le_add_of_nonneg_right q)
  next u =>
    rw [zero_sub,abs_neg]
    have m := w.right i u
    exact (co _ m _ (in_field_space f m l) k.le ((M.le_opNorm _).trans
      (by rw [k,mul_one];exact r))).trans (le_add_of_nonneg_left (by positivity))

end

/-! Closing the operator norm estimate without storing the exceptional square. -/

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

theorem total_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (d : GoodColumns J K Q (adjoint A₀) a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀) :
    ‖A₀‖ ≤ dR E*(dR E*(8*a+b)+a) := by
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u : b ≤ dR E*(8*a+b) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 8*a)).trans (le_mul_of_one_le_left (by positivity) dp)
  refine square_op_norm s p c d ?_
  rw [f,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
    intro i
    let e := stdOrthonormalBasis ℝ Q
    change ‖Q.starProjection (A₀ (e i))‖ ≤ _
    refine le_trans (unit_detect q (Q.starProjection_apply_mem _) ?_) u
    intro y m n
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
    exact co _ (e i).prop _ m (e.orthonormal.norm_eq_one i).le n.le
  apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
  intro i
  let e := stdOrthonormalBasis ℝ Qᗮ
  let P := fieldLine J K (e i)
  change ‖P.starProjection (A₀ (e i))‖ ≤ _
  refine unit_detect (q.trans u) (P.starProjection_apply_mem _) ?_
  intro y m n
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
  have k : ‖(e i : E)‖ = 1 := e.orthonormal.norm_eq_one i
  obtain ⟨M,l,rfl,r⟩ := line_scalar s m k n
  exact line_trace s f dim p q c co tr l r (e i).prop k

end

/-! A conjugate difference has zero trace against every commuting scalar. -/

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

theorem twist_cancel (X : Rot E) (j : J*op Z = op Z*J) (k : K*op Z = op Z*K) :
    TwistZero J K (op (Z⁻¹*X*Z)-op X) := by
  intro M l
  have h := congrArg (adjoint (E:=E) (F:=E)) (l.comm j k)
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),realTr_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem conjugate_entry (X Z : Rot E) (x y : E) :
    ⟪(op (Z⁻¹*X*Z) - op X) x,y⟫ =
      ⟪X (Z x-x),Z y⟫ + ⟪X x,Z y-y⟫ := by
  rw [map_mul,map_mul,mul_assoc,← reverse_adj,sub_apply,inner_sub_left]
  change ⟪(adjoint (op Z)) (X (Z x)),y⟫-⟪X x,y⟫ = _
  rw [adjoint_inner_left,op_apply,map_sub,inner_sub_left,inner_sub_right]
  ring

theorem quiet_corner (X : Rot E) (v : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖) (p : 0 ≤ b) :
    SmallCorner Q (op (Z⁻¹*X*Z)-op X) (2*b) := by
  intro x h y g n m
  rw [conjugate_entry,two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [X.norm_map,Z.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) m).trans
      ((v x h).trans (mul_le_of_le_one_right p n))
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) n).trans
    ((v y g).trans (mul_le_of_le_one_right p m))

end

/-! Absorbing the polynomial column error and exponentially small corner error. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem quiet_budget (big : 120000000 ≤ t) (dim : d ≤ t^74767000)
    (p : tower t 26972280 ≤ a) (lo : (tower t 26942780)⁻¹ ≤ b) :
    100*(d:ℝ)^2*invPower t 200000000 ≤ 1 ∧
    100*(d:ℝ)^2*(a^6)⁻¹ ≤ b := by
  have h : 6000001 ≤ t := by omega
  have y : (d:ℝ) ≤ power t 74767000 := Nat.cast_le.mpr dim
  have g := dim_ceiling big dim
  have o : 100 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have q : 100*(d:ℝ)^2 ≤ tower t 26942780 :=
    (mul_le_mul o (pow_le_pow_left₀ (by positivity) g 2) (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))
  have u : tower t 26943447 ≤ a^6 :=
    ((tower_mono h (by decide)).trans p).trans (le_self_pow₀ ((tower_one _ _).trans p) (by decide))
  have l := noise_floor big q u 1 (by decide)
  rw [pow_one] at l
  refine ⟨?_,l.trans lo⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) y 2) (by norm_num)) (invPower_pos h _).le).trans ?_
  rw [power_pow]
  exact (power_inv_gain (k:=1) h (by decide) (by norm_num)).trans (invPower_one h _)

theorem quiet_absorb {d : ℝ} (dp : 1 ≤ d) (v : 0 ≤ a) (hp : 0 < b)
    (u : 100*d^2*a ≤ 1) (w : 100*d^2*δ ≤ b) :
    d*(d*(8*(2*a*b)+2*δ)+2*a*b) < b := by
  have p := mul_le_mul_of_nonneg_right u hp.le
  have q := mul_le_mul_of_nonneg_right (le_self_pow₀ dp (by decide : 2 ≠ 0))
    (mul_nonneg v hp.le)
  linarith only [p,q,w,hp]

end

/-! Every small word with a sufficiently short commutator almost commutes with the quiet set. -/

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

theorem FieldDesign.quiet_step (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (mem : X⁻¹*(Z⁻¹*X*Z) ∈ (relatives s B)^reachLong t η)
    (x : ‖offset X‖ ≤ invPower t 3000000001) :
    ‖op (Z⁻¹*X*Z)-op X‖ < (tower t 26942780)⁻¹ := by
  by_contra! lo
  have y : ‖offset (Z⁻¹*X*Z)‖ ≤ invPower t 3000000001 := by
    rw [offset,shift_back]
    exact (back_bound _ _).trans x
  obtain ⟨c,d⟩ := m.off_difference z mem lo x y
  have q := quiet_corner X (m.quiet Z h) (by positivity)
  have w := twist_cancel X (word_central z.left (m.words h)) (word_central z.right (m.words h))
  have a := (pulse_ranks z.big z.high.le m.rank).1
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have b := z.big
  have v := (invPower_pos (by omega : 6000001 ≤ t) 200000000).le
  have i := (inv_pos.mpr (tower_pos _ _)).trans_le lo
  have o := total_test z.units m.field (by omega) (by positivity) (by positivity) c d q w
  obtain ⟨u,g⟩ := quiet_budget z.big z.dim z.large lo
  exact (quiet_absorb dp v i u g).not_ge o

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthTurnPrice -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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
    (tower t 26942113)^2*((tower t 26942113)^2)^k ≤ tower t 26942780 := by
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
    ((pow_add t 26942113 9).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthBallConj -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Almost commutativity in a fixed operator ball for words satisfying the small-ball test. -/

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

theorem near_pair (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74767000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (u : BallWord D L₁ n (invPower t 3000000001) b X)
    (v : BallWord D L₁ n (invPower t 3000000001) b Y)
    (x : ‖offset X‖ ≤ 1/4) (y : ‖offset Y‖ ≤ 1/4)
    (len : t^16*n ≤ L₁)
    (c : b ≤ tower t 26942113*(tower t 26942780)⁻¹) :
    commError (op X) Y ≤ (tower t 26942113)⁻¹ := by
  obtain ⟨k,e,r,l⟩ := turn_depth big
  have tp : 6000001 ≤ t := by omega
  have d : 2*dR E ≤ tower t 26942113 :=
    (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big tp _ (by decide : 2 ≤ 3)))
      (dim_ceiling big dim) (dR_nonneg _) (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise tp (by decide) (by omega)))
  have h := turn_induction o sym bp u v (x.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2))
    (y.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2)) (by norm_num) e
    ((Nat.mul_le_mul_right _ l).trans len) _ d (tower_one _ _)
  have g : (16:ℝ)^k ≤ tower t 26942113 := by
    rw [← Nat.cast_ofNat (n:=16),← Nat.cast_pow]
    exact poly_under big l ((by omega : 16 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)
  rw [← turn_norm]
  exact turn_root (tower_one _ _) (tower_pos _ _) (norm_nonneg _) (by positivity)
    (h.trans (mul_le_mul g c bp (tower_pos _ _).le)) (turn_price big r)

end

/-! Testing a matrix against its adjoint. Adapted from PowerGap.MixedEntry and MixedWitness. -/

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

theorem adjoint_test (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      bracketEntry (back g (reflectGap (fieldLine J K x) M))
        (back k (reflectGap (fieldLine J K x) (adjoint M))) p w R S =
        -(4:ℝ) * ⟪R.symm (offLine J K M x),S.symm (offLine J K M x)⟫ := by
  let L := fieldLine J K x
  have h : 12*(finrank ℝ (lineGuard Q L M)+8) < finrank ℝ E := by
    have i := guard_rank Q L M
    have l : finrank ℝ L ≤ 4 := line_rank_le _ _ _
    omega
  obtain ⟨p,w,e,u,v,y,z⟩ := pair_perp s R S (lineGuard Q L M)
    (show Q ≤ _ from le_trans le_sup_left le_sup_left) h
  have m := fieldLine_self J K x
  obtain ⟨u₁,u₂,u₃,_,_⟩ := guard_orthogonal m u
  obtain ⟨v₁,v₂,v₃,_,_⟩ := guard_orthogonal m v
  have st : lineGuard Q L M = lineGuard Q L (adjoint M) := by
    rw [lineGuard,lineGuard,adjoint_adjoint]
    exact congrArg ((Q ⊔ L) ⊔ ·) (sup_comm _ _)
  rw [st] at y
  obtain ⟨_,y₂,_,_,y₅⟩ := guard_orthogonal m y
  refine ⟨p,w,lineSwap J K (R p) x,lineSwap J K (S w) x,e,field_sign s (field_sub u₁ f),
    field_sign s (field_sub v₁ f),?_⟩
  unfold bracketEntry
  apply bracket_at
  · rw [back_at,swap_vanish (perp_symmetry y₂) z (y₅ _ (fieldLine_self _ _ _)),map_zero]
  · rw [back_at,swap_reflect s (by rw [R.norm_map,e.left,n]) u₂ u₃,map_smul]
    rfl
  · rw [adj_back,adj_back,adj_reflect,adjoint_adjoint,back_at,
      swap_reflect s (by rw [S.norm_map,e.right,n]) v₂ v₃,map_smul]
    rfl

theorem adjoint_witness (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      ⟪R.symm (offLine J K M x),S.symm (offLine J K M x)⟫^2 ≤
        (bracketEntry (back g M) (back k (adjoint M)) p w R S)^2 := by
  obtain ⟨p,w,g,k,e,u,v,i⟩ := adjoint_test s f n M R S d
  rw [reflectGap,reflectGap,back_sub,back_sub,← back_chain,← back_chain,bracket_rectangle] at i
  have a := field_sign s f
  rcases four_entries i with j|j|j|j
  · exact ⟨p,w,g,k,e,u,v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,v,j⟩
  · exact ⟨p,w,_,_,e,u,a.product v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,a.product v,j⟩

end

/-! The two inputs to the fourth-moment comparison can be different. Adapted from PowerGap.ChangingBrackets. -/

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

variable {R₀ S₀ : Rot E}

theorem shift_pair (l : Pace.Sketch.MomentLaw μ t Q J K) (u : Admissible Q J K R₀)
    (v : Admissible Q J K S₀) (o : 4 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (b : ‖N‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back R₀ M) (back S₀ N) x y R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M N x y R S)^2) + 8*(dR E)^6*(tower t 518560)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M N x y R S)^2
  have i := Pace.Sketch.shift_second (U:=S₀) l ⟨v.left,v.right,v.fix⟩ o (fun R S => f (R₀*R) S)
    (fun R => Pace.Sketch.test_bracket_second a b p q (R₀*R))
  have j := Pace.Sketch.shift_second (U:=R₀) l ⟨u.left,u.right,u.fix⟩ o (fun S R => f R S) (Pace.Sketch.test_bracket_first a b p q)
  have k : twoDraw μ (fun R S => f (R₀*R) (S₀*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 518560)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    rw [show Pace.Sketch.dR E = dR E from rfl] at j ⊢
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

theorem back_op (R X : Rot E) : back R (op X) = op (R⁻¹*X*R) := by
  rw [back,reverse_adj,map_mul,map_mul]

theorem adjoint_estimate
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (p : LinePair J K Q x y) :
    twoDraw law (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤ a^2 := by
  refine (two_draw_le law (g := fun _ _ => a^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := m r hr s hs
    rw [error_reversed,← commError_adjoint,commError,norm_sub_rev] at b
    rw [bracketEntry,← adj_back,back_op,back_op]
    apply (sq_abs _).symm.le.trans
    refine pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p.right.le).trans ?_) 2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [p.left,mul_one]
    exact b
  simp only [twoDraw,Law.mean_const]

end

/-! Exponential column control from almost commuting conjugates, with no cubic remainder. -/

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

theorem pair_fourth (z : Pace.Sketch.PulseData law u Q J K b) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1)
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (e : 8*(dR E)^6*(tower u 518560)⁻¹ ≤ a^2) :
    ‖offLine J K (op X) x‖^4 ≤ b^2*a^2 := by
  let v := offLine J K (op X) x
  let F (R S : Rot E) := ⟪R.symm v,S.symm v⟫^2
  have p : twoDraw law F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(2*a^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr w hw
    obtain ⟨x₀,y₀,R,S,i,j,k,h⟩ := adjoint_witness z.scalar f n (op X) r.2 w.2 z.dim
    refine ⟨_,_,_,_,h,(shift_pair z.moment j k z.order (norm_op X)
      ((adjoint.norm_map _).le.trans (norm_op X)) i.left.le i.right.le).trans ?_⟩
    linarith only [adjoint_estimate m i,e]
  refine (drawn_gram law v).trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
  refine le_trans ?_ z.large.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [show 0 ≤ ((finrank ℝ E:ℝ)^2+1)^4 by positivity]

end

/-! Room for the fourth power estimates at the transverse scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem pair_margin (big : 120000000 ≤ t) (dim : d ≤ t^74767000) (y : RootWindow t u) :
    8*(d:ℝ)^6*(tower u 518560)⁻¹ ≤ ((tower t 26942113)⁻¹)^2 ∧
    (power t 400000000)^2*((tower t 26942113)⁻¹)^2 ≤ ((tower t 26941447)⁻¹)^4 := by
  have h : 6000001 ≤ t := by omega
  have b : power t 400000000 ≤ tower t 26941447 :=
    poly_under big le_rfl (le_trans (by decide : 400000000 ≤ 120000000^2)
      (Nat.pow_le_pow_left big 2)) (by decide)
  refine ⟨(pulse_noise big y dim).2.1.trans ?_,?_⟩
  · rw [inv_pow,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos _ _) _)
    exact (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by decide)) 2).trans
      (pow_le_pow_right₀ (tower_one _ _) (by decide))
  rw [← mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (power_pos h _).le (inv_pos.mpr (tower_pos _ _)).le)
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))

end

/-! Allowing conjugation by the averaging law while keeping the small-ball test. -/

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

theorem BallWord.inv (h : BallWord D L₁ n δ b X) (sym : D⁻¹ = D) :
    BallWord D L₁ n δ b X⁻¹ :=
  ⟨word_inv sym h.mem,h.bound.inv⟩

omit [FiniteDimensional ℝ E] in
theorem BallWord.conj (h : BallWord D L₁ n δ b X) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (g : Y ∈ D^q) (le : L₂ + 2*q ≤ L₁) :
    BallWord D L₂ (n+2*q) δ b (Y⁻¹*X*Y) := by
  have m := inner_word sym (word_inv sym g) h.mem
  rw [inv_inv] at m
  exact ⟨m,h.bound.conj o sym g le⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem shifted_size (Y X : Rot E) :
    ‖offset (Y⁻¹*X*Y)‖ = ‖offset X‖ := by
  simpa only [inv_inv] using inner_offset Y⁻¹ X

theorem BallWord.near_conjugates (h : BallWord D L₁ n (invPower t 3000000001) b X)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74767000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (x : ‖offset X‖ ≤ 1/4) (len : t^16*(n+2*q)+2*q ≤ L₁)
    (c : b ≤ tower t 26942113*(tower t 26942780)⁻¹) (u : Y ∈ D^q) (v : Z ∈ D^q) :
    commError (op (Y⁻¹*X*Y)) (Z⁻¹*X*Z) ≤ (tower t 26942113)⁻¹ :=
  near_pair big dim o sym bp (h.conj o sym u len) (h.conj o sym v len)
    ((shifted_size _ _).le.trans x) ((shifted_size _ _).le.trans x) le_rfl c

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthBallEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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
  t^16*(n+2*reachField η (tower t 26972280))+2*reachField η (tower t 26972280)

theorem FieldDesign.near_off (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (cert : BallWord (relatives s B) L₁ n (invPower t 3000000001) b X)
    (bp : 0 ≤ b) (c : b ≤ tower t 26942113*(tower t 26942780)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 26941447)⁻¹ := by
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
    (bp : 0 ≤ b) (c : b ≤ tower t 26942113*(tower t 26942780)⁻¹)
    (e : ‖offset X‖ ≤ 1/4) (len : conjugateCost t n η ≤ L₁) :
    GoodColumns J K Q (op X) (tower t 26941447)⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t 26941447)⁻¹ := by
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

theorem fixed_ball_margin (big : 120000000 ≤ t) (dim : d ≤ t^74767000)
    (dp : 1 ≤ (d:ℝ)) (low : tower t 26972280 ≤ a) :
    let r := (tower t 26941447)⁻¹
    let e := ((a:ℝ)^6)⁻¹
    2*(d:ℝ)*((d:ℝ)*((d:ℝ)*(8*(2*r)+2*e)+2*r)) ≤ ((tower t 26940780)⁻¹)^2 := by
  let r := (tower t 26941447)⁻¹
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
  have b : 40*(d:ℝ)^3 ≤ tower t 26940780 := by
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

def reachNear (t : ℕ) (η : ℝ) := 2^(t^26942780)*reachField η (tower t 26972280)

theorem near_span (big : 120000000 ≤ t) (η : ℝ) :
    let n := reachNear t η
    reachField η (tower t 26972280) ≤ n ∧
      2*(conjugateCost t (6*n) η+4*n)+2*n ≤ reachLong t η := by
  have h : 6000001 ≤ t := by omega
  let q := reachField η (tower t 26972280)
  let b : ℕ := 2^(t^26942780)
  have l : 30*t^16 ≤ b := by
    have j : 30*t^16 ≤ t^17 := by rw [pow_succ' t 16];exact Nat.mul_le_mul_right _ (by omega)
    have v := poly_under big j ((by omega : 17 ≤ t).trans (Nat.le_self_pow (by decide) _))
      (by decide : 3 ≤ 26942780)
    unfold tower at v
    unfold b
    exact_mod_cast v
  have s : b^2 ≤ 2^(t^26943447) := by
    have v := tower_raise h (by decide : 26942780 < 26943447) (by omega : 2 ≤ t)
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
  change 2*(t^16*(6*(b*q)+2*q)+2*q+4*(b*q))+2*(b*q) ≤ 2^(t^26943447)*q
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
    p^4 ≤ reachField η (tower t 26972280) :=
  reach_lower z.room.2.1 (tower_pos _ _) z.large ((tower_one _ _).trans z.large)
    ((le_mul_of_one_le_right z.room.2.1.le (tower_one _ _)).trans z.small)

theorem FieldDesign.ball_start (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (len : 2*L₁+2*n ≤ reachLong t η)
    (le : reachField η (tower t 26972280) ≤ n) :
    BallWord (relatives s B) L₁ n (invPower t 3000000001) (tower t 26942780)⁻¹ Z := by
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
    commError (op X) Z ≤ (tower t 26940780)⁻¹ := by
  obtain ⟨q,k⟩ := near_span z.big η
  have cert := m.ball_start z h k q
  obtain ⟨f,g⟩ := cert.initial (rel_one z.ne) (relatives_inv s B) x
  have l : ‖offset (turnComm X Z)‖ ≤ 1/4 :=
    (turn_first X Z).trans (by linarith only [u])
  have tp := z.big
  have r : (2:ℝ) ≤ tower t 26942113 :=
    le_trans (by norm_num) (tower_big (by omega) _ (by decide))
  have o := (inv_pos.mpr (tower_pos t 26942780)).le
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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthSignSpace -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Maximum finite packings in a bounded image, including for infinite index sets. -/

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

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}

structure MaximumNet (P : I → Prop) (f : I → G₁) (ρ : ℝ) (s : Finset I) : Prop where
  good : ∀ i ∈ s, P i
  apart : Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  maximum : ∀ v : Finset I, (∀ i ∈ v, P i) →
    Rotations.Apart v (fun i j => ‖f i-f j‖) ρ → v.card ≤ s.card

theorem maximum_net (P : I → Prop) (f : I → G₁) (hp : ∃ i, P i)
    (unit : ∀ i, P i → ‖f i‖ ≤ 1) (rp : 0 < ρ) :
    ∃ s : Finset I, s.Nonempty ∧ MaximumNet P f ρ s := by
  classical
  obtain ⟨l,h⟩ := pow_unbounded_of_one_lt ((1+ρ/2)/(ρ/2)) (by norm_num : (1:ℝ)<2)
  have m := (div_lt_iff₀ (by positivity : 0 < ρ/2)).mp h
  let N := 2^(l*finrank ℝ G₁)
  let ok (s : Finset I) := (∀ i ∈ s, P i) ∧ Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  have bound (s : Finset I) (v : ok s) : s.card ≤ N :=
    ball_count s f (by positivity) m.le (fun i hi => unit _ (v.1 _ hi)) fun i hi j hj ne =>
      le_trans (by linarith : ρ/2+ρ/2 ≤ ρ) (v.2 i hi j hj ne).le
  let C := (range (N+1)).filter fun n => ∃ s : Finset I, ok s ∧ s.card = n
  have keep (s : Finset I) (v : ok s) : s.card ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound s v)),s,v,rfl⟩
  obtain ⟨i,u⟩ := hp
  have e : ({i} : Finset I).card ∈ C := keep _ (by simp [ok,Rotations.Apart,u])
  obtain ⟨n,g,b⟩ := exists_max_image C id ⟨_,e⟩
  obtain ⟨s,v,rfl⟩ := (mem_filter.mp g).2
  refine ⟨s,card_pos.mp ((by simp : 0 < ({i} : Finset I).card).trans_le (b _ e)),
    v.1,v.2,?_⟩
  exact fun t r a => b _ (keep t ⟨r,a⟩)

end

/-! Finite comparison under every isometry preserving the admissible set. -/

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

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}

omit [FiniteDimensional ℝ G₁] [NormedSpace ℝ G₁]

theorem MaximumNet.cover (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (i : I) (p : P₁ i) : ∃ j ∈ F₁, ‖u₁ i-u₁ j‖ ≤ ρ := by
  classical
  by_contra! a
  have d : i ∉ F₁ := fun v => (a _ v).not_ge (by simpa using rp)
  have v : ∀ j ∈ insert i F₁, P₁ j := by
    intro j h
    rcases mem_insert.mp h with rfl|l
    · exact p
    exact g.good j l
  have r : Rotations.Apart (insert i F₁) (fun x y => ‖u₁ x-u₁ y‖) ρ := by
    intro j h k w ne
    rcases mem_insert.mp h with rfl|l <;> rcases mem_insert.mp w with eq|m
    · exact (ne eq.symm).elim
    · exact a _ m
    · rw [eq]; exact (a _ l).trans_eq (norm_sub_rev _ _)
    exact g.apart _ l _ m ne
  have t := g.maximum _ v r
  rw [card_insert_of_notMem d] at t
  omega

theorem MaximumNet.shift (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (T : I → I) (inj : Function.Injective T) (mem : ∀ i, P₁ i → P₁ (T i))
    (iso : ∀ i j, ‖u₁ (T i)-u₁ (T j)‖ = ‖u₁ i-u₁ j‖)
    {f h : I → ℝ} (fp : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 ≤ h i)
    (w : ∀ i j, ‖u₁ (T i)-u₁ j‖ ≤ ρ → f i ≤ h j) :
    ∑ i ∈ F₁, f i ≤ ∑ i ∈ F₁, h i := by
  classical
  have m : ∀ i ∈ F₁ ∪ F₁.image T, P₁ i := by
    intro i v
    rcases mem_union.mp v with b|c
    · exact g.good i b
    obtain ⟨j,q,rfl⟩ := mem_image.mp c
    exact mem j (g.good _ q)
  have c : Optimal F₁ (F₁ ∪ F₁.image T) (fun i j => ‖u₁ i-u₁ j‖) ρ (fun _ => 1) := by
    refine ⟨subset_union_left,g.apart,?_⟩
    intro v e a
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using
      (Nat.cast_le (α:=ℝ)).mpr (g.maximum v (fun i hi => m _ (e hi)) a)
  simpa only [one_mul] using c.test (Finset.Subset.refl F₁) (fun _ _ => norm_sub_rev _ _)
    (fun i => by simpa using rp) (fun _ _ => zero_le_one) T inj
    (fun i hi => mem_union_right _ (mem_image_of_mem T hi)) iso
    (F:=f) (G:=h) (fun i _ => fp i) (fun i _ => hp i) (fun i _ j _ => w i j)

end

/-! Two field reflections send any vector on the good space to any vector of equal length. -/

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

theorem good_transitive (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (g : x ∈ Qᗮ) (h : y ∈ Qᗮ) (eq : ‖x‖ = ‖y‖) :
    ∃ U, Admissible Q J K U ∧ U x = y := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have t : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have b := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  let z := ‖x‖ • u
  have k : z ∈ Qᗮ := Qᗮ.smul_mem _ (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d)
  have w : z ∈ Pᗮ := Pᗮ.smul_mem _ (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d)
  have n : ‖z‖ = ‖x‖ := by rw [show z = _ from rfl,norm_smul,e,mul_one,Real.norm_of_nonneg
    (norm_nonneg _)]
  have i := field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) w)
  have j := field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) w)
  have r (v : E) (q : v ∈ Qᗮ) : fieldLine J K v ≤ Qᗮ :=
    field_free s (by rwa [f])
  refine ⟨_,(field_sign s (field_sub (r _ k) (r _ h))).product
    (field_sign s (field_sub (r _ g) (r _ k))),?_⟩
  change negateOn _ (negateOn _ x) = y
  rw [field_swap s n.symm (perp_symmetry i),field_swap s (n.trans eq) j]

end

/-! Finite rotation averages comparable after translating any unit coordinate test. -/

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
theorem rot_entry_shift (U X Y : Rot E) (c : ‖op (X*U)-op Y‖ ≤ ρ)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ⟪x,U y⟫ ≤ ρ + ⟪X x,Y y⟫ := by
  rw [← X.inner_map_map x (U y),← sub_le_iff_le_add,← inner_sub_right]
  change ⟪X x,(op (X*U)-op Y) y⟫ ≤ ρ
  refine (real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans
    (((op (X*U)-op Y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) v).trans c))

theorem finite_rotations (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a : ℝ) (p : 0 < ρ) :
    ∃ T : Finset (Rot E), T.Nonempty ∧ (∀ U ∈ T, Admissible Q J K U) ∧
      ∀ X, Admissible Q J K X → ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ U ∈ T, exp (|a| * ⟪x,U y⟫)) ≤ exp (|a| * ρ) * ∑ U ∈ T, exp (|a| * ⟪X x,U y⟫) := by
  have one : Admissible Q J K 1 :=
    ⟨by rw [map_one,mul_one,one_mul],by rw [map_one,mul_one,one_mul],fun _ _ => rfl⟩
  obtain ⟨T,t,g⟩ := maximum_net (Admissible Q J K) op ⟨1,one⟩ (fun U _ => norm_op U) p
  refine ⟨T,t,g.good,?_⟩
  intro X h x y u v
  rw [Finset.mul_sum]
  refine g.shift p.le (X*·) (mul_right_injective _) (fun _ i => h.product i)
    (fun i j => by rw [map_mul,map_mul,← mul_sub,op_left]) (fun _ => by positivity)
      (fun _ => by positivity) ?_
  intro U V c
  rw [← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (rot_entry_shift U X V c u v) (abs_nonneg _)

end

/-! An elementary subgaussian estimate for a finite average of signs. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def rademacher (s : Bool) : ℝ := if s then 1 else -1

theorem sign_pair (a : ℝ) :
    ∑ b : Bool, exp (rademacher b * a) ≤ 2*exp (a^2) := by
  simp only [Fintype.sum_bool,rademacher,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul]
  by_cases h : |a| ≤ 1
  · have i := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    have j := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-a| ≤ 1))).2
    rw [even_two.neg_pow] at j
    linarith only [i,j,Real.add_one_le_exp (a^2)]
  have v := le_self_pow₀ (le_of_not_ge h : 1 ≤ |a|) (by decide : 2 ≠ 0)
  rw [sq_abs] at v
  linarith only [exp_le_exp.mpr ((le_abs_self _).trans v),
    exp_le_exp.mpr ((neg_le_abs _).trans v)]

theorem sign_exp (f : Fin n → ℝ) :
    ∑ s : Fin n → Bool, exp (∑ i, rademacher (s i) * f i) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp (∑ i, (f i)^2) := by
  let g (i : Fin n) (s : Bool) := exp (rademacher s*f i)
  have h : ∏ i, ∑ b, g i b ≤ ∏ i, (2*exp ((f i)^2)) :=
    prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => sign_pair _)
  rw [Fintype.prod_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  simp only [g,← Real.exp_sum] at h
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat] using h

end

/-! Flat sign vectors in a real orthonormal basis. -/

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

omit [FiniteDimensional ℝ E]

def signAxis (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) : E :=
  ∑ i, rademacher (w i) • b₀ i

theorem sign_axis_norm (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) :
    ‖signAxis b₀ w‖^2 = (n:ℝ) := by
  have h (i : Fin n) : ⟪signAxis b₀ w,b₀ i⟫ = rademacher (w i) := by
    rw [signAxis,sum_inner]
    simp [real_inner_smul_left,b₀.inner_eq_ite]
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner]
  calc
    _ = ∑ _i : Fin n, (1:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [real_inner_comm (signAxis b₀ w),h]
      cases w i <;> norm_num [rademacher]
    _ = _ := by simp

theorem axis_square (b₀ : OrthonormalBasis (Fin n) ℝ E) (y : E) (c : ℝ) :
    ∑ i, (c*⟪b₀ i,y⟫)^2 = c^2*‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,real_inner_comm (b₀ i),sq ⟪b₀ i,y⟫]

theorem sign_axis_exp (b₀ : OrthonormalBasis (Fin n) ℝ E) (p : ‖y‖ ≤ 1) (a c : ℝ) :
    ∑ w : Fin n → Bool, exp (a*⟪c • signAxis b₀ w,y⟫) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp ((a*c)^2) := by
  have i := sign_exp (fun i => (a*c)*⟪b₀ i,y⟫)
  rw [axis_square] at i
  refine le_trans ?_ (i.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg y) p)))
    (Nat.cast_nonneg _)))
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  rw [real_inner_smul_left,signAxis,sum_inner,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left]
  ring

end

/-! Subgaussian coordinates on a unit sphere in the good subspace. -/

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

theorem sign_space (P : Submodule ℝ E) (h : 0 < finrank ℝ P)
    (x : E) (a : ℝ) :
    ∃ v : (Fin (finrank ℝ P) → Bool) → E,
      (∀ w, v w ∈ P ∧ ‖v w‖ = ‖x‖) ∧
      ∀ y : E, ‖y‖ ≤ 1 →
        ∑ w, exp (a*⟪v w,y⟫) ≤
          (Fintype.card (Fin (finrank ℝ P) → Bool):ℝ)*exp (a^2*‖x‖^2/(finrank ℝ P:ℝ)) := by
  let e := stdOrthonormalBasis ℝ P
  let z := (finrank ℝ P:ℝ)
  have hp : 0 < z := by unfold z; exact_mod_cast h
  let c := ‖x‖ / √z
  let v (w : Fin (finrank ℝ P) → Bool) := c • signAxis e w
  refine ⟨fun w => v w,fun w => ⟨(v w).prop,?_⟩,?_⟩
  · change ‖c • signAxis e w‖ = ‖x‖
    have g := congrArg Real.sqrt (sign_axis_norm e w)
    rw [sqrt_sq (norm_nonneg _)] at g
    rw [norm_smul,g,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'
  intro y u
  have n : ‖P.orthogonalProjectionOnto y‖ ≤ 1 := (P.norm_starProjection_apply_le y).trans u
  have b := sign_axis_exp e n a c
  rw [show (a*c)^2 = a^2*‖x‖^2/z by
    unfold c
    rw [mul_pow,div_pow,sq_sqrt hp.le,mul_div_assoc]] at b
  refine le_trans ?_ b
  apply sum_le_sum
  intro w _
  change exp (a*⟪(v w : E),y⟫) ≤ exp (a*⟪(v w : E),P.starProjection y⟫)
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (v w).prop]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthResidualPath -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthRotationTail -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! A maximum packing in a thin image has small logarithmic cardinality. -/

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

structure ImageMesh (M : E →L[ℝ] E) (F : Finset E) : Prop where
  unit : ∀ x ∈ F, ‖x‖ ≤ 1
  near : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖M x-M y‖ ≤ 1/10000
  size : (F.card:ℝ) ≤ exp (dR E / 10^9)

theorem mesh_distance (p : ‖M‖ ≤ 1) (q : ‖M*Pᗮ.starProjection‖ ≤ a) (r : 0 ≤ a)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ‖M x-M y‖ ≤ ‖P.orthogonalProjectionOnto x-P.orthogonalProjectionOnto y‖ + (a+a) := by
  have h (z : E) (w : ‖z‖ ≤ 1) : ‖M (Pᗮ.starProjection z)‖ ≤ a :=
    ((M*Pᗮ.starProjection).le_opNorm z).trans
      ((mul_le_mul q w (norm_nonneg _) r).trans_eq (mul_one _))
  have k := (M.le_opNorm (P.starProjection x - P.starProjection y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) p)
  rw [map_sub] at k
  have e (z : E) : M (P.starProjection z) + M (Pᗮ.starProjection z) = M z := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [← e x,← e y,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add k ((norm_sub_le _ _).trans (add_le_add (h x u) (h y v))))

theorem small_mesh (p : ‖M‖ ≤ 1) (q : ‖vec M‖^2 ≤ dR E / 10^20) :
    ∃ F, ImageMesh M F := by
  classical
  obtain ⟨F,_,m⟩ := maximum_net (fun x : E => ‖x‖ ≤ 1) (fun x => M x)
    ⟨0,by simp⟩ (fun x hx => (M.le_opNorm x).trans ((mul_le_mul p hx (norm_nonneg _)
      zero_le_one).trans_eq (mul_one _))) (by norm_num : (0:ℝ) < 1/10000)
  refine ⟨F,m.good,m.cover (by norm_num),?_⟩
  obtain ⟨P,d,b⟩ := singular_cut M (by norm_num : (0:ℝ) ≤ 1/40000)
  rw [← vec_square] at d
  have apart (x : E) (u : x ∈ F) (y : E) (v : y ∈ F) (ne : x ≠ y) :
      1/40000+1/40000 ≤ ‖P.orthogonalProjectionOnto x-P.orthogonalProjectionOnto y‖ := by
    have a : 1/10000 < ‖M x-M y‖ := m.apart x u y v ne
    linarith only [a,mesh_distance p b (by norm_num) (m.good x u) (m.good y v)]
  have h := ball_count F (fun x => P.orthogonalProjectionOnto x) (a:=1/40000) (R:=1)
    (l:=16) (by norm_num) (by norm_num)
    (fun x hx => (P.norm_starProjection_apply_le x).trans (m.good x hx)) apart
  calc
    _ ≤ (2:ℝ)^(16*finrank ℝ P) := by exact_mod_cast h
    _ ≤ (exp 1)^(16*finrank ℝ P) := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      unfold dR at *
      linarith only [d,q]

end

/-! Reduce large operator norm to a single positive directional test. -/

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

variable {C₁ C₂ : Finset E}

omit [FiniteDimensional ℝ E] in
theorem mesh_contract (p : ‖M‖ ≤ 1) (v : ‖x‖ ≤ 1) : ‖M x‖ ≤ 1 :=
  (M.le_opNorm x).trans ((mul_le_mul p v (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

omit [FiniteDimensional ℝ E] in
theorem unit_witness (p : 0 ≤ a) (h : a < ‖M‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ a < ‖M x‖ := by
  by_contra! u
  apply h.not_ge
  apply opNorm_le_bound _ p
  intro y
  by_cases v : y = 0
  · simp [v]
  have b := norm_pos_iff.mpr v
  have m := u (‖y‖⁻¹ • y) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ b.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b,mul_comm] at m
  exact m

theorem mesh_witness (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁)
    (v : ImageMesh M C₂) (h : 1/1000 < ‖M*op X*M‖) :
    ∃ i ∈ C₁, ∃ j ∈ C₂, 1/2000 < ⟪adjoint M i,X (M j)⟫ := by
  obtain ⟨y,q,d⟩ := unit_witness (by norm_num) h
  by_contra! m
  refine d.not_ge (norm_from_tests _ ?_)
  intro x r
  obtain ⟨i,hi,a⟩ := u.near x r
  obtain ⟨j,hj,b⟩ := v.near y q
  have s := ((real_inner_le_norm (adjoint M x-adjoint M i) (X (M y))).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((X.norm_map _).le.trans (mesh_contract p q)))).trans a
  have t := ((real_inner_le_norm (adjoint M i) (X (M y-M j))).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (mesh_contract ((adjoint.norm_map _).le.trans p) (u.unit i hi)))).trans ((X.norm_map _).le.trans b)
  rw [inner_sub_left] at s
  rw [map_sub,inner_sub_right] at t
  change ⟪M (X (M y)),x⟫ ≤ _
  rw [real_inner_comm,← adjoint_inner_left]
  linarith only [s,t,m i hi j hj]

end

/-! Explicit exponential rate for a single pair of unit balls. -/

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

variable {C₁ C₂ : Finset E}

omit [FiniteDimensional ℝ E] in
theorem mesh_rate (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (c : ‖P₀ x‖ ≤ 1/100000)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) (e : (n:ℝ)*ρ ≤ 1/100000) :
    (n:ℝ)*(dR E/10000*ρ)+dR E/10000*⟪P₀ x,y⟫+
      (dR E/10000)^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖P₀ x‖^2) ≤ 22*dR E/10^9 := by
  have b : 0 < dR Qᗮ := by linarith only [d,p]
  have h : (dR E/10000)^2/dR Qᗮ ≤ 20*dR E/10^9 := by
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  have q := ((real_inner_le_norm (P₀ x) y).trans
    (mul_le_of_le_one_right (norm_nonneg _) v)).trans c
  have w := mul_le_of_le_one_right (by positivity : 0 ≤ (dR E/10000)^2/dR Qᗮ)
    (show ‖x‖^2-‖P₀ x‖^2 ≤ 1 by
      nlinarith only [u,norm_nonneg x,sq_nonneg ‖P₀ x‖])
  change _ + (dR E/10000)^2/dR Qᗮ*_ ≤ _
  linarith only [w,h,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left q p.le]

theorem thin_moment (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K (dR E/10000) ρ T)
    (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (e : (n:ℝ)*ρ ≤ 1/100000)
    (a : ∀ i ∈ s, ‖f i‖ ≤ 1) (b : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (c : ∀ i ∈ s, ‖P₀ (f i)‖ ≤ 1/100000) (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (dR E/10000*⟪f i,U (g i)⟫)) ≤
      (∑ i ∈ s, w₀ i)*exp (22*dR E/10^9) := by
  obtain ⟨U,r,v⟩ := u.average h a b w
  refine ⟨U,r,v.trans ?_⟩
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mesh_rate p d (c i hi) (a i hi) (b i hi) e)) (w i hi)

end

/-! A union estimate over the two image meshes without absolute-value signs. -/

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

variable {C₁ C₂ : Finset E}

def mesh_test (M : E →L[ℝ] E) (B : I → Rot E) (U : Rot E) (w₀ : I → ℝ)
    (j : I × (E × E)) : ℝ :=
  w₀ j.1 * exp (dR E/10000*⟪adjoint M j.2.1,U (B j.1 (M j.2.2))⟫)

theorem mesh_lower (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (B : I → Rot E) (X : Rot E) :
    (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) * exp (50*dR E/10^9) ≤
      ∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), mesh_test M B X w₀ j := by
  have nn (i : I) (h : i ∈ s) (j : E × E) : 0 ≤ mesh_test M B X w₀ (i,j) :=
    mul_nonneg (w _ h) (exp_pos _).le
  rw [Finset.sum_product,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => 1/1000 < ‖M * op (X*B i) * M‖) s)
    fun i hi _ => sum_nonneg fun j _ => nn i hi j)
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h⟩ := mem_filter.mp hi
  obtain ⟨x,hx,y,hy,d⟩ := mesh_witness p u v h
  refine le_trans ?_ (single_le_sum (f:=fun j => mesh_test M B X w₀ (i,j))
    (fun j _ => nn i a j) (show (x,y) ∈ C₁ ×ˢ C₂ from mem_product.mpr ⟨hx,hy⟩))
  apply mul_le_mul_of_nonneg_left _ (w _ a)
  apply exp_le_exp.mpr
  change _ ≤ dR E/10000 * ⟪adjoint M x,(X*B i) (M y)⟫
  have e : 0 ≤ dR E := by unfold dR; positivity
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left d.le
    (by positivity : 0 ≤ dR E/10000))

theorem mesh_sum (u : ImageMesh (adjoint M) C₁) (v : ImageMesh M C₂)
    (w : ∑ i ∈ s, w₀ i = 1) :
    (∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), w₀ j.1) * exp (22*dR E/10^9) ≤ exp (24*dR E/10^9) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum,w,mul_one,card_product,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul u.size v.size (by positivity)
    (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

end

/-! Exponential tail for one product of allowed local rotations against any probability list. -/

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

variable {C₁ C₂ : Finset E}

theorem ProjectionPath.tail (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (B : I → Rot E) (w : ∀ i ∈ s, 0 ≤ w₀ i) (tot : ∑ i ∈ s, w₀ i = 1) :
    ∃ X, RotationPath D Q J K n X ∧
      (∑ i ∈ s with 1/1000 < ‖M * op (X*B i) * M‖, w₀ i) ≤ exp (-(dR E/10^8)) := by
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  let ρ := (1/100000:ℝ)/((n:ℝ)+1)
  have e : (n:ℝ)*ρ ≤ 1/100000 := by
    unfold ρ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T,k⟩ := sphere_average sc f dim (by positivity : 0 ≤ dR E/10000)
    (by unfold ρ; positivity : 0 < ρ)
  have q := (adjoint.norm_map _).le.trans p
  obtain ⟨C₁,u⟩ := small_mesh q (by rw [vec_adjoint];exact h)
  obtain ⟨C₂,v⟩ := small_mesh p h
  let L := s ×ˢ (C₁ ×ˢ C₂)
  have a (j : I × E × E) (m : j ∈ L) : ‖j.2.1‖ ≤ 1 :=
    u.unit _ (mem_product.mp (mem_product.mp m).2).1
  have b (j : I × E × E) (m : j ∈ L) : ‖B j.1 (M j.2.2)‖ ≤ 1 :=
    ((B _).norm_map _).le.trans
      (mesh_contract p (v.unit _ (mem_product.mp (mem_product.mp m).2).2))
  have z (j : I × E × E) (m : j ∈ L) : ‖P₀ (adjoint M j.2.1)‖ ≤ 1/100000 :=
    ((P₀*adjoint M).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (a j m)).trans c)
  obtain ⟨X,r,l⟩ := thin_moment path k d half e (s:=L) (f:=fun j => adjoint M j.2.1)
    (g:=fun j => B j.1 (M j.2.2)) (w₀:=fun j => w₀ j.1)
    (fun j m => mesh_contract q (a j m)) b z (fun _ m => w _ (mem_product.mp m).1)
  refine ⟨X,r,le_of_mul_le_mul_right ?_ (exp_pos (50*dR E/10^9))⟩
  refine (mesh_lower p u v w B X).trans (l.trans ((mesh_sum u v tot).trans ?_))
  rw [← exp_add,exp_le_exp]
  linarith only [d]

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthTravelDesign -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! Approximate left invariance at a prescribed order for one isometry. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def StableTest (μ : Law E) (X : Rot E) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |μ.mean (testProd z w) - μ.mean (fun U => testProd z w (X*U))| ≤ δ

omit [FiniteDimensional ℝ E]

theorem prod_test (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1) (U : Rot E) :
    ‖testProd z w₁ U‖ ≤ 1 := by
  rw [testProd,Real.norm_eq_abs,abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => (inner_estimate _ (b i)).trans ((U.norm_map _).le.trans (a i)))).trans_eq (by simp)

theorem prod_move (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1)
    (rp : 0 ≤ ρ) (ord : Fintype.card Ω ≤ k) (close : ‖op X-op Y‖ ≤ ρ) :
    ‖testProd z w₁ X-testProd z w₁ Y‖ ≤ (k:ℝ)*ρ := by
  have e := product_change univ
    (fun i => ⟪X (z i),w₁ i⟫) (fun i => ⟪Y (z i),w₁ i⟫)
    rp zero_le_one (fun i => (inner_estimate _ (b i)).trans ((X.norm_map _).le.trans (a i)))
      (fun i => (inner_estimate _ (b i)).trans ((Y.norm_map _).le.trans (a i))) fun i => by
        rw [← inner_sub_left,one_mul]
        exact (inner_estimate _ (b i)).trans (((op X-op Y).le_opNorm (z i)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (a i)).trans close))
  rw [card_univ,one_pow,mul_one] at e
  rw [Real.norm_eq_abs]
  exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) rp)

theorem stable_basic (a : μ.Compares D ρ ε β) (p : 0 ≤ ε) (r : 0 ≤ ρ)
    (x : X ∈ D) (k : ℕ) :
    StableTest μ X k (2*ε+(1+ε)*(k*ρ)+2*β) := by
  intro I _ ord z w l m
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact a.vector p x (prod_test l m) (fun _ _ => prod_move l m r ord) (by positivity)

end

/-! Transport of a product test through left and right composition. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

theorem prod_after (X Y : Rot E) (z w : Ω → E) :
    testProd z w (X*Y) = testProd z (fun i => X.symm (w i)) Y := by
  apply prod_congr rfl
  intro i _
  change ⟪X (Y (z i)),w i⟫ = _
  rw [← X.symm.inner_map_map,X.symm_apply_apply]

theorem StableTest.after (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (V*U)) -
      μ.mean (fun U => testProd z w₁ (V*(X*U)))| ≤ δ := by
  simp only [prod_after V]
  exact h ord z _ l fun i => (V.symm.norm_map _).le.trans (r i)

theorem StableTest.before (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (U*V)) -
      μ.mean (fun U => testProd z w₁ (X*(U*V)))| ≤ δ :=
  h ord (fun j => V (z j)) w₁ (fun j => (V.norm_map _).le.trans (l j)) r

theorem StableTest.mul (h : StableTest μ X k δ) (g : StableTest μ Y k η) :
    StableTest μ (X*Y) k (δ+η) := by
  intro I _ ord z w l r
  simp only [mul_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add (h ord z w l r) (g.after ord l r X))

theorem StableTest.weaken (h : StableTest μ X k δ) (o : l ≤ k) (e : δ ≤ η) :
    StableTest μ X l η :=
  by intro _ _ ord z w a b; exact (h (ord.trans o) z w a b).trans e

theorem StableTest.poly {F : Rot E → ℝ} (h : StableTest μ X k δ) (p : 0 ≤ δ)
    (o : l ≤ k) (u : PolyTest l a F) :
    |μ.mean F - μ.mean (fun U => F (X*U))| ≤ a*δ := by
  apply u (expect μ - (expect μ).comp (changeBy X)) _ p
  intro I _ m z w v n
  exact h (m.trans o) z w v n

end

/-! A comparison law that absorbs every atom inherits the approximate symmetries of the absorbed law. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

theorem mean_atoms (μ : Law E) (F G : Rot E → ℝ)
    (p : ∀ i ∈ μ.atoms, |F i.2-G i.2| ≤ δ) : |μ.mean F-μ.mean G| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (μ.pos _ hi)]
    exact mul_le_mul_of_nonneg_left (p i hi) (μ.pos _ hi)
  rw [← sum_mul,μ.total,one_mul]

theorem mixed_laws (μ ν : Law E) (F : Rot E → Rot E → ℝ) :
    μ.mean (fun U => ν.mean (fun V => F U V)) =
      ν.mean (fun V => μ.mean (fun U => F U V)) := by
  simp only [Law.mean,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem absorb_test (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1) (Y : Rot E) :
    |μ.mean (fun U => testProd z w₁ (Y*U)) -
      μ.mean (fun U => ν.mean (fun V => testProd z w₁ (Y*(V*U))))| ≤ δ := by
  rw [mixed_laws μ ν]
  refine le_trans ?_ (mean_atoms ν (fun _ => μ.mean (fun U => testProd z w₁ (Y*U)))
    (fun V => μ.mean (fun U => testProd z w₁ (Y*(V*U))))
    fun i hi => StableTest.after (h i hi) ord l r Y)
  rw [Law.mean_const]

theorem StableTest.transfer (m : StableTest ν X k ε)
    (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ) :
    StableTest μ X k (δ+ε+δ) := by
  intro I _ ord z w l r
  have a := absorb_test h ord l r 1
  simp only [one_mul] at a
  have b := mean_atoms μ (fun U => ν.mean (fun V => testProd z w (V*U)))
    (fun U => ν.mean (fun V => testProd z w (X*(V*U))))
    fun i _ => m.before ord l r i.2
  have c := absorb_test h ord l r X
  rw [abs_sub_comm] at c
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add a b)) c)

end

/-! Moment comparison for every allowed path, with linear accumulation of errors. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

structure TravelLaw (μ : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (k : ℕ) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  left : ∀ X, Admissible Q J K X → StableTest μ X k δ
  localTest : ∀ V ∈ D, ∀ X, Admissible Q J K X → StableTest μ (V*X*V⁻¹) k δ

theorem travel_law (inv : ∀ U ∈ D, U⁻¹ ∈ D) (z : ∀ r ∈ ν.atoms, r.2 ∈ D)
    (h : LeftMoments ν Q J K k ε) (m : ∀ X ∈ D, StableTest μ X k δ)
    (p : 0 ≤ δ) (r : 0 ≤ ε) :
    TravelLaw μ D Q J K k (4*δ+ε) := by
  have a (X : Rot E) (v : Admissible Q J K X) : StableTest μ X k (δ+ε+δ) :=
    StableTest.transfer (ν:=ν) (h X v) fun i hi => m _ (z i hi)
  refine ⟨by positivity,fun X v => StableTest.weaken (a X v) le_rfl (by linarith),?_⟩
  intro V hv X v
  exact StableTest.weaken (StableTest.mul (StableTest.mul (m _ hv) (a X v)) (m _ (inv V hv)))
    le_rfl (by linarith)

theorem TravelLaw.path (m : TravelLaw μ D Q J K k δ) (v : RotationPath D Q J K n X) :
    StableTest μ X k ((n:ℝ)*δ) := by
  induction v with
  | start =>
    intro I _ ord z w l r
    simp only [one_mul,sub_self,abs_zero,Nat.cast_zero,zero_mul]
    exact le_rfl
  | @step V n U X a b _ ih =>
    refine StableTest.weaken (StableTest.mul (m.localTest V a X b) ih) le_rfl ?_
    push_cast
    linarith

end

/-! A common scale for the word lengths in the comparison argument. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def heightN (t h : ℕ) := 2^(t^h)
def windowN (t h : ℕ) (η : ℝ) := heightN t h * reachField η (tower t 26972280)

theorem height_cast (t h : ℕ) : (heightN t h : ℝ) = tower t h := by
  simp [heightN,tower]

theorem height_pos (t h : ℕ) : 0 < heightN t h := by unfold heightN; positivity

theorem height_le (big : 120000000 ≤ t) (h : j ≤ k) : heightN t j ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),height_cast,height_cast]
  exact tower_mono (by omega) h

theorem height_raise (big : 120000000 ≤ t) (h : j < k) (c : m ≤ t) :
    heightN t j^m ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,height_cast,height_cast]
  exact tower_raise (by omega) h c

theorem height_poly (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : n ≤ heightN t j := by
  rw [← Nat.cast_le (α:=ℝ),height_cast]
  exact poly_under big bound l large

theorem window_mono (big : 120000000 ≤ t) (h : j ≤ k) (η : ℝ) :
    windowN t j η ≤ windowN t k η := Nat.mul_le_mul_right _ (height_le big h)

theorem window_mul (big : 120000000 ≤ t) (h : j < k) (u : n ≤ heightN t j) (η : ℝ) :
    n * windowN t j η ≤ windowN t k η := by
  rw [windowN,windowN,← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ u).trans ((sq _).symm.le.trans (height_raise big h (by omega)))

theorem window_base (t h : ℕ) (η : ℝ) :
    reachField η (tower t 26972280) ≤ windowN t h η :=
  Nat.le_mul_of_pos_left _ (height_pos _ _)

end

/-! Enough room to compare every product of up to t to the tenth power entries. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def travelCost (t : ℕ) :=
  let e := (tower t 26939447)⁻¹
  2*e+(1+e)*((t^10:ℕ)*e)+2*e

theorem travel_small {c : ℝ} (big : 80000 ≤ a) (low : a^3 ≤ b) (upper : b ≤ c)
    (small : (n:ℝ) ≤ a) :
    4*(2*b⁻¹+(1+b⁻¹)*((n:ℝ)*b⁻¹)+2*b⁻¹)+c⁻¹ ≤ a⁻¹ := by
  have ap : 1 ≤ a := by linarith only [big]
  have bp := (one_le_pow₀ ap).trans low
  have p : 0 < a := by linarith only [ap]
  have q : 0 < b := by linarith only [bp]
  have e := inv_le_one_of_one_le₀ bp
  have r := inv_anti₀ q upper
  calc
    _ ≤ (17+8*(n:ℝ))*b⁻¹ := by
      linarith only [r,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*b⁻¹)]
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ q p,one_mul]
      refine le_trans ?_ low
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ p.le
      nlinarith only [big,small]

theorem travel_accuracy (big : 120000000 ≤ t) :
    4*travelCost t+(tower t 26962280)⁻¹ ≤ (tower t 26939113)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  exact travel_small (tower_big h _ (by decide))
    (tower_raise h (by decide) (by omega)) (tower_mono h (by decide))
    (poly_under big (le_refl (t^10)) ((by omega : 10 ≤ t).trans
      (Nat.le_self_pow (by decide) _)) (by decide))

end

/-! The auxiliary comparison law fits inside the word window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def travelSteps (t d : ℕ) :=
  heightN t 26939447*(t^27187999*d^2+0+1)

theorem travel_span (big : 120000000 ≤ t) (dim : d ≤ t^74767000) (η : ℝ) :
    windowN t 26938780 η * travelSteps t d ≤ windowN t 26940113 η := by
  have h : 6000001 ≤ t := by omega
  have c : t^27187999*d^2+0+1 ≤ heightN t 26939447 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t 74767000 from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by decide : 27187999 ≤ (74767000:ℕ)))).trans m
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
  have b : travelSteps t d ≤ heightN t 26939780 := by
    refine (Nat.mul_le_mul_left (heightN t 26939447) c).trans ?_
    rw [← sq]
    exact height_raise big (by decide) (by omega)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (window_mono big (by decide : 26938780 ≤ 26939780) η)).trans
    (window_mul big (by decide) b η)

end

/-! A law supported on actual words with approximate invariance under every shorter word. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def LawWords (μ : Law E) (D : Finset (Rot E)) (n : ℕ) : Prop :=
  ∀ r ∈ μ.atoms, r.2 ∈ D^n

theorem travel_atoms (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74767000)
    (one : 1 ∈ D) (η : ℝ) :
    ∃ μ, LawWords μ D (windowN t 26940113 η) ∧
      ∀ X ∈ D^(windowN t 26938780 η), StableTest μ X (t^10) (travelCost t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 26939447
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 26939447:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=travelSteps t (finrank ℝ E)) (a:=0)
    (D^(windowN t 26938780 η)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,fun X x => stable_basic m ep.le ep.le x _⟩
  intro r hr
  obtain ⟨k,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ k).trans (travel_span big dim η)) v

end

/-! A single short comparison law works for all path choices at once. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem TravelLaw.weaken (r : TravelLaw μ D Q J K k δ) (b : δ ≤ ε) :
    TravelLaw μ D Q J K k ε :=
  ⟨r.pos.trans b,fun X v => StableTest.weaken (r.left X v) le_rfl b,
    fun V m X v => StableTest.weaken (r.localTest V m X v) le_rfl b⟩

theorem FieldDesign.travel (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) :
    ∃ μ, LawWords μ (relatives s B) (windowN t 26940113 η) ∧
      TravelLaw μ ((relatives s B)^windowN t 26938780 η) Q J K (t^10)
        (tower t 26939113)⁻¹ := by
  have a := z.big
  have one := rel_one (R:=B) z.ne
  obtain ⟨μ,w,h⟩ := travel_atoms z.big z.dim one η
  have o : t^10 ≤ t^13343000 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : LeftMoments law Q J K (t^10) (tower t 26962280)⁻¹ := by
    intro V v I _ ord
    exact m.test V v (ord.trans o)
  have d : 0 ≤ travelCost t := by
    have := tower_pos t 26939447
    unfold travelCost
    positivity
  exact ⟨μ,w,(travel_law (fun _ x => word_inv (relatives_inv s B) x)
    (fun _ r => pow_subset_pow_right one (window_base t _ _) (m.atom one r))
    e h d (inv_nonneg.mpr (tower_pos _ _).le)).weaken (travel_accuracy a)⟩

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthTravelEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

/-! A nonnegative trace polynomial detects a large singular value. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def tailTrace (M : E →L[ℝ] E) (k : ℕ) := realTr ((adjoint M*M)^k)

theorem tail_trace_data (M : E →L[ℝ] E) (k : ℕ) :
    ∃ a : Fin (finrank ℝ E) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ ‖M‖^2) ∧
      (∀ c : ℝ, 0 ≤ c → (∀ i, a i ≤ c) → ‖M‖^2 ≤ c) ∧
      tailTrace M k = ∑ i, (a i)^k := by
  obtain ⟨b,a,d,h⟩ := gram_diagonal (Y:=M)
  have u : ‖adjoint M*M‖ = ‖M‖^2 := (norm_adjoint_comp_self M).trans (sq _).symm
  refine ⟨a,h,fun i => (le_abs_self _).trans ((d.eval_le i).trans_eq u),?_,?_⟩
  · intro c p v
    exact u.symm.le.trans (diagonal_bound b b _ a d.eval p fun i => ⟨h i,v i⟩)
  have e (i : Fin (finrank ℝ E)) (l : ℕ) : ((adjoint M*M)^l) (b i) = (a i)^l • b i := by
    induction l with
    | zero => rw [pow_zero,pow_zero,one_smul];rfl
    | succ l ih =>
      rw [pow_succ,pow_succ]
      change ((adjoint M*M)^l) ((adjoint M*M) (b i)) = _
      rw [d.eval,map_smul,ih,smul_smul,mul_comm]
  rw [tailTrace,realTr_basis b]
  exact sum_congr rfl fun i _ => by
    rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]

theorem tail_trace_bounds (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ tailTrace M k ∧ tailTrace M k ≤ dR E * (‖M‖^2)^k := by
  obtain ⟨a,p,q,_,e⟩ := tail_trace_data M k
  rw [e]
  refine ⟨sum_nonneg fun i _ => pow_nonneg (p _) _,?_⟩
  exact (sum_le_sum fun i _ => pow_le_pow_left₀ (p i) (q i) k).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rfl)

theorem tail_trace_lower (p : 0 ≤ a) (q : a < ‖M‖) (k : ℕ) :
    (a^2)^k ≤ tailTrace M k := by
  obtain ⟨b,h,_,u,e⟩ := tail_trace_data M k
  have v : ∃ i, a^2 < b i := by
    by_contra! g
    exact (pow_lt_pow_left₀ q p (by decide : 2 ≠ 0)).not_ge (u _ (sq_nonneg _) g)
  obtain ⟨i,g⟩ := v
  rw [e]
  exact (pow_le_pow_left₀ (sq_nonneg _) g.le k).trans (single_le_sum
    (f:=fun i => (b i)^k) (fun i _ => pow_nonneg (h _) _) (mem_univ i))

end

/-! Degree and coefficient bounds for the spectral test on the first draw. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def cross (M : E →L[ℝ] E) (R S : Rot E) := M*op (R*S⁻¹)*M

def gauge (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) := tailTrace (cross M R S) k

omit [FiniteDimensional ℝ E] in
theorem cross_short (p : ‖M‖ ≤ 1) (R S : Rot E) : ‖cross M R S‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans
    ((pulse_norm_mul _ _).trans p))

theorem cross_test (p : ‖M‖ ≤ 1) (S : Rot E) :
    MatrixTest 1 (dR E^2) (fun R => cross M R S) := by
  have q := (norm_mul_le (op S⁻¹) M).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans p)
  have t := ((MatrixTest.fixed p).mul test_op).mul (MatrixTest.fixed q)
  simp only [cross,map_mul,← mul_assoc]
  simp only [← mul_assoc] at t
  exact t.weaken (by decide) (by ring_nf;exact le_rfl)

theorem gauge_test (p : ‖M‖ ≤ 1) (k : ℕ) (S : Rot E) :
    PolyTest (2*k) (dR E * (dR E)^(6*k)) (fun R => gauge M k R S) := by
  have h := cross_test p S
  have a := h.adj.mul h
  have b (l : ℕ) : MatrixTest (2*l) ((dR E)^(6*l))
      (fun R => (adjoint (cross M R S) * cross M R S)^l) := by
    induction l with
    | zero =>
      simp only [mul_zero,pow_zero]
      exact MatrixTest.fixed (opNorm_le_bound _ zero_le_one fun _ => by simp)
    | succ l ih =>
      simp only [pow_succ _ l]
      exact (ih.mul a).weaken (by omega) (by rw [Nat.mul_succ,pow_add];ring_nf;exact le_rfl)
  let e := stdOrthonormalBasis ℝ E
  have g := poly_sum (I:=Fin (finrank ℝ E)) univ fun i _ =>
    b k (e i) (e i) (e.orthonormal.1 i).le (e.orthonormal.1 i).le
  simp only [card_univ,Fintype.card_fin] at g
  simp_rw [gauge,tailTrace,realTr_basis e]
  exact g

end

/-! A positive weighted polynomial majorant for rare directional motion. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

def weightCost (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d^6*(d*d^(6*k)))
def weightBound (d : ℝ) (k : ℕ) := (10000:ℝ)^k*(4*d)
def charged (W : Rot E → Rot E → ℝ) (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) :=
  (10000:ℝ)^k*(W R S * gauge M k R S)

theorem charged_test (p : ‖M‖ ≤ 1) (k : ℕ)
    (f : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S)) (S : Rot E) :
    PolyTest (4+2*k) (weightCost (dR E) k) (fun R => charged W M k R S) := by
  have c := ((f S).mul (gauge_test p k S)).scale (10000^k)
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 10000^k)] at c
  exact c

theorem charged_pos (p : 0 ≤ W R₀ S₀) (M : E →L[ℝ] E) (k : ℕ) :
    0 ≤ charged W M k R₀ S₀ :=
  mul_nonneg (by positivity) (mul_nonneg p (tail_trace_bounds _ _).1)

theorem charged_pay (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : 1/100 < ‖cross M R₀ S₀‖) :
    W R₀ S₀ ≤ charged W M k R₀ S₀ := by
  unfold charged gauge
  rw [mul_left_comm]
  apply le_mul_of_one_le_right p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_trace_lower (by norm_num) v k)
    (by positivity : (0:ℝ) ≤ 10000^k))
  rw [← mul_pow]
  norm_num

theorem charged_bound (p : ‖M‖ ≤ 1) (m : W R₀ S₀ ≤ 4) (k : ℕ) :
    charged W M k R₀ S₀ ≤ weightBound (dR E) k := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul m (g.trans ?_)
    (tail_trace_bounds _ _).1 (by norm_num)) (by positivity)
  exact mul_le_of_le_one_right e (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (cross_short p _ _)))

end

/-! The spectral majorant absorbs a fixed fraction on the favorable event. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem charged_low (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : ‖cross M R₀ S₀‖ ≤ 1/1000)
    (d : 4*dR E ≤ 100^k) : charged W M k R₀ S₀ ≤ W R₀ S₀/4 := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  have q : gauge M k R₀ S₀ ≤ dR E*((1/1000)^2)^k :=
    g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) v 2) k) e)
  unfold charged
  rw [mul_left_comm,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ p
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 10000^k)).trans ?_
  rw [mul_left_comm,← mul_pow,show (10000:ℝ)*((1/1000)^2) = 100⁻¹ by norm_num,
    inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [d]

omit [FiniteDimensional ℝ E] in
theorem draw_weights (μ : Law E) (W : Rot E → Rot E → ℝ) :
    twoDraw μ W =
      ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2*W i.1.2 i.2.2 := by
  simp only [twoDraw,Law.mean,smul_eq_mul,Finset.sum_product,mul_assoc,Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
theorem weights_total (μ : Law E) :
    ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2 = 1 := by
  simp only [Finset.sum_product,← Finset.mul_sum,μ.total,mul_one]

omit [FiniteDimensional ℝ E] in
theorem shift_first (u : StableTest μ X k δ) (p : 0 ≤ δ) (m : n ≤ k)
    (W : Rot E → Rot E → ℝ) (w : ∀ S, PolyTest n a (fun R => W R S)) :
    |twoDraw μ W - twoDraw μ (fun R S => W (X*R) S)| ≤ a*δ := by
  rw [draws_comm,draws_comm μ (fun R S => W (X*R) S)]
  exact mean_atoms μ _ _ fun i _ => u.poly p m (w i.2)

end

/-! Compare a fourth degree test with its weighted spectral majorant before a shift. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

omit [FiniteDimensional ℝ E] in
theorem rare_bound (bad : I → Prop) [DecidablePred bad] (F G : I → ℝ)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (p : ∀ i ∈ s, 0 ≤ G i)
    (h : ∀ i ∈ s, ¬bad i → F i ≤ G i/4) (u : ∀ i ∈ s, F i ≤ a) :
    (∑ i ∈ s, w₀ i * F i) ≤ (∑ i ∈ s, w₀ i * G i)/4+(∑ i ∈ s with bad i, w₀ i)*a := by
  rw [Finset.sum_div,sum_filter,Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  split
  · exact (mul_le_mul_of_nonneg_left (u i hi) (w i hi)).trans
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg (w i hi) (p i hi)) (by norm_num)))
  next m =>
    rw [zero_mul,add_zero,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi m) (w i hi)

theorem draw_pay (μ : Law E) (M : E →L[ℝ] E) (k : ℕ) (p : ∀ R S, 0 ≤ W R S)
    (c : 0 ≤ a) (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms,
      ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ a) :
    twoDraw μ W ≤ a+twoDraw μ (charged W M k) := by
  rw [draw_weights,draw_weights]
  conv => rhs; lhs; rw [← one_mul a,← weights_total μ,Finset.sum_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨u,v⟩ := mem_product.mp hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (μ.pos _ u) (μ.pos _ v))
  rcases le_or_gt ‖cross M i.1.2 i.2.2‖ (1/100) with l | l
  · exact (h _ u _ v l).trans (le_add_of_nonneg_right (charged_pos (p _ _) _ _))
  exact (charged_pay (p _ _) k l).trans (le_add_of_nonneg_left c)

end

/-! One left shift makes the weighted spectral majorant small over a pair of independent draws. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem draw_shift (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (μ : Law E) (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4) (d : 4*dR E ≤ 100^k) :
    ∃ X, RotationPath D Q J K n X ∧
      twoDraw μ (fun R S => charged W M k (X*R) S) ≤
        twoDraw μ (fun R S => W (X*R) S)/4+exp (-(dR E/10^8))*weightBound (dR E) k := by
  let B (i : Mark E × Mark E) := i.1.2*i.2.2⁻¹
  let ht (i : Mark E × Mark E) := μ.mass i.1 * μ.mass i.2
  have pos (i) (u : i ∈ μ.atoms ×ˢ μ.atoms) : 0 ≤ ht i :=
    mul_nonneg (μ.pos _ (mem_product.mp u).1) (μ.pos _ (mem_product.mp u).2)
  obtain ⟨X,r,g⟩ := path.tail sc f dim half p h c B pos (weights_total μ)
  refine ⟨X,r,?_⟩
  rw [draw_weights,draw_weights]
  have u : 0 ≤ weightBound (dR E) k := by unfold weightBound dR;positivity
  refine (rare_bound (fun i : Mark E × Mark E => 1/1000 < ‖M*op (X*B i)*M‖) (fun i => charged W M k (X*i.1.2) i.2.2)
    (fun i => W (X*i.1.2) i.2.2) pos (fun _ _ => w _ _) ?_
    (fun _ _ => charged_bound p (b _ _) k)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right g u))
  intro i _ l
  apply charged_low (w _ _) k _ d
  rw [cross,mul_assoc X]
  exact le_of_not_gt l

end

/-! Transfer an estimate from all good pairs of words to the full average. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem draw_absorb (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (law : TravelLaw μ D Q J K l δ)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (d : 4*dR E ≤ 100^k) (o : 4+2*k ≤ l)
    (e₁ : 4*dR E^6*((n:ℝ)*δ) ≤ ε)
    (e₂ : weightCost (dR E) k*((n:ℝ)*δ) ≤ ε)
    (e₃ : exp (-(dR E/10^8))*weightBound (dR E) k ≤ ε) (ep : 0 ≤ ε)
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ ε) :
    twoDraw μ W ≤ 5*ε := by
  obtain ⟨X,r,g⟩ := draw_shift path sc f dim half p h c μ w b d
  have u : StableTest μ X l ((n:ℝ)*δ) := law.path r
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) law.pos
  have a := abs_le.mp ((shift_first u z (by omega) W v).trans e₁)
  have q := abs_le.mp ((shift_first u z o (charged W M k) (charged_test p k v)).trans e₂)
  linarith only [g,a.1,q.2,e₃,draw_pay μ M k w ep small,ep]

end

/-! The coefficient costs of the polynomial tests are negligible on the comparison scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem weight_price (big : 120000000 ≤ t) (dim : d ≤ t^74767000) :
    4*(d:ℝ)^6 ≤ tower t 8 ∧ weightCost d (t^4) ≤ tower t 8 ∧
    weightBound d (t^4) ≤ tower t 8 ∧ 4*(d:ℝ) ≤ 100^(t^4) ∧ 4+2*t^4 ≤ t^10 := by
  have h : 6000001 ≤ t := by omega
  have c := dim_ceiling big dim
  let b := tower t 7
  have large : 10000 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have a : 4 ≤ tower t 3 := le_trans (by norm_num) large
  have u : tower t 3 ≤ b := tower_mono h (by decide)
  have e := a.trans u
  have r := c.trans u
  have f : 0 ≤ b := (tower_pos _ _).le
  have y : (tower t 3)^(t^4) = b := by
    unfold b tower
    rw [← pow_mul,← pow_add]
  have v := (pow_le_pow_left₀ (by norm_num) large (t^4)).trans_eq y
  have g := (pow_le_pow_left₀ (by positivity) c (t^4)).trans_eq y
  have funs : ∀ m : ℕ, m ≤ 16 → b^m ≤ tower t 8 :=
    fun m l => tower_raise h (by decide) (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (funs 7 (by decide))
    rw [pow_succ' b 6]
    gcongr
  · rw [weightCost,mul_comm 6,pow_mul]
    refine (mul_le_mul v (mul_le_mul (mul_le_mul e (pow_le_pow_left₀ (by positivity) r 6)
      (by positivity) f) (mul_le_mul r (pow_le_pow_left₀ (by positivity) g 6) (by positivity) f)
      (by positivity) (by positivity)) (by positivity) f).trans ?_
    exact le_trans (by ring_nf;exact le_rfl) (funs 15 (by decide))
  · unfold weightBound
    exact (mul_le_mul v (mul_le_mul e r (by positivity) f) (by positivity) f).trans
      ((by ring_nf;exact le_rfl : b*(b*b) ≤ b^3).trans (funs 3 (by decide)))
  · refine (mul_le_mul a c (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact (tower_raise h (by decide : 3 < 4) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 100) _)
  · have j := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 5 ≤ 10)
    have l : 4 ≤ t^4 := (by omega : 4 ≤ t).trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ' t 4] at j
    exact le_trans (by omega : _ ≤ 3*t^4) ((Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans j)

end

/-! Two error comparisons for all admissible lengths and ambient dimensions. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem travel_margin (big : 120000000 ≤ t) (le : n ≤ heightN t 26938113)
    (e : a ≤ tower t 8) :
    a*((n:ℝ)*(tower t 26939113)⁻¹) ≤ (tower t 26938780)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have l : (n:ℝ) ≤ tower t 26938113 := by rw [← height_cast];exact_mod_cast le
  have b : a*(n:ℝ) ≤ tower t 26938780 := by
    refine (mul_le_mul (e.trans (tower_mono h (by decide : 8 ≤ 26938113))) l
      (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact tower_raise h (by decide) (by omega)
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

theorem tail_margin (big : 120000000 ≤ t) (hi : t^74649000 < d)
    (e : a ≤ tower t 8) :
    exp (-((d:ℝ)/10^8))*a ≤ (tower t 26938780)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have x : 10^8 * t^26939113 ≤ d := by
    refine (Nat.mul_le_mul_right _ (by omega : 10^8 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hi.le
  have y : tower t 26939113 ≤ exp ((d:ℝ)/10^8) := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (t^26939113)).trans ?_
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast x
  rw [Real.exp_neg,mul_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (exp_pos _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (e.trans (tower_mono h (by decide : 8 ≤ 26938780)))
    (tower_pos _ _).le).trans ((sq _).symm.le.trans
      ((tower_raise h (by decide) (by omega)).trans y))

end

/-! One simultaneous residual projection for a fixed set of conjugators. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem tilt_window (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74767000)
    (D : Finset (Rot E)) (Q : Submodule ℝ E) :
    ∃ n ≤ heightN t 26938113, ∃ P, ProjectionPath D Q n P ∧
      Residual D Q P (tower t 26937447)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have c := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 26937447))
  have l : 1 < tower t 26937447 := lt_of_lt_of_le (by norm_num) (tower_big h _ (by decide))
  apply residual_path D Q (inv_nonneg.mpr (tower_pos _ _).le)
  rw [height_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right c (sq_nonneg _)) ?_
  rw [← pow_succ']
  exact (pow_lt_pow_right₀ l (by decide : 2+1 < 4)).trans_le
    (tower_raise h (by decide) (by omega))

def ThinInput (t : ℕ) (D : Finset (Rot E)) (Q : Submodule ℝ E) (M : E →L[ℝ] E) : Prop :=
  ‖M‖ ≤ 1 ∧ ‖vec M‖^2 ≤ dR E/10^20 ∧
  ∀ P : E →L[ℝ] E, ‖P‖ ≤ 1 → Residual D Q P (tower t 26937447)⁻¹ →
    ‖P*adjoint M‖ ≤ 1/100000

end

/-! The comparison estimate at the final word lengths. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}

theorem FieldDesign.weighted (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (l : TravelLaw μ D Q J K (t^10) (tower t 26939113)⁻¹)
    (input : ThinInput t D Q M)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 →
      W r.2 s.2 ≤ (tower t 26938780)⁻¹) :
    twoDraw μ W ≤ 5*(tower t 26938780)⁻¹ := by
  obtain ⟨n,le,P,path,res⟩ := tilt_window z.big z.dim D Q
  obtain ⟨e₁,e₂,e₃,d,o⟩ := weight_price z.big z.dim
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have r : dR E ≤ 2*dR Qᗮ := by
    have g := Q.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*finrank ℝ Qᗮ)
  exact draw_absorb path z.units m.field (by omega) r input.1 input.2.1
    (input.2.2 P path.contract res) l w b v d o
    (travel_margin z.big le e₁) (travel_margin z.big le e₂)
    (tail_margin z.big z.high e₃) (inv_nonneg.mpr (tower_pos _ _).le) small

end

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtySixthNormalSpread -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtySixth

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
    (cost : (n:ℝ)*(b+2*(tower t 26937447)⁻¹) ≤ 1/100000) :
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

end ThirtySixth
end Front
end BGT.Gap.Power.Rotations
end
