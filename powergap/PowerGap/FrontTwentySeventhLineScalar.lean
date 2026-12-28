/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRootLaw

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Choose enough local directions to exceed the given covering budget. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem pulse_ranks {w : ℕ} (big : 120000000 ≤ t) (dim : t^70479000 ≤ d)
    (rk : w ≤ t^70405000) :
    12*(w+20) < d ∧ 4*w+8+8*t^63000000 ≤ d ∧ 2*t^124100000 ≤ (t^63000000)^2 := by
  have tp : 0 < t := by omega
  have e := Nat.pow_le_pow_right tp (by decide : (63000000:ℕ) ≤ 70405000)
  have a : 1000*t^70405000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ t)).trans
      ((pow_succ' t 70405000).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans dim))
  have g : 0 < t^70405000 := by positivity
  refine ⟨by omega,by omega,?_⟩
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t 124100000).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem root_coeff (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    32 ≤ power t 400000000 ∧
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 400000000)^2 ∧
    16*(d:ℝ)^2 < (power t 400000000)^5 := by
  have h : 6000001 ≤ t := by omega
  have a : (d:ℝ) ≤ power t 71300000 := Nat.cast_le.mpr dim
  have z := power_pos h 71300000
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [power_pow] at b
  have e : (d:ℝ)^2+1 ≤ power t 148000000 := by
    linarith only [b,power_one h (71300000*2),power_gain h (by decide : 71300000*2 < (148000000:ℕ))
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have f := pow_le_pow_left₀ (by positivity) e 4
  rw [power_pow] at f
  have g : 52*((d:ℝ)^2+1)^4+2 ≤ power t 600000000 := by
    linarith only [f,power_one h (148000000*4),power_gain h
      (by decide : 148000000*4 < (600000000:ℕ)) (by norm_num : (54:ℝ) ≤ 6000001)]
  have w := mul_le_mul a g (by positivity) z.le
  rw [power_mul] at w
  rw [power_pow,power_pow]
  refine ⟨?_,?_,?_⟩
  · linarith only [power_one h 1,power_gain h (by decide : 1 < (400000000:ℕ))
      (by norm_num : (32:ℝ) ≤ 6000001)]
  · linarith only [w,power_pos h (71300000+600000000),power_gain h
      (by decide : 71300000+600000000 < (400000000:ℕ)*2) (by norm_num : (2:ℝ) ≤ 6000001)]
  · linarith only [b,power_pos h (71300000*2),power_gain h
      (by decide : 71300000*2 < (400000000:ℕ)*5) (by norm_num : (17:ℝ) ≤ 6000001)]

end

/-! The precision cost of the fourth moment and the covering balls. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem noise_floor (big : 120000000 ≤ t) {x b : ℝ}
    (s : x ≤ tower t 26239270) (c : tower t 26239937 ≤ b)
    (m : ℕ) (small : m ≤ 6) :
    x*b⁻¹ ≤ ((tower t 26239270)⁻¹)^m := by
  have p := tower_pos t 26239270
  have q := (tower_pos t 26239937).trans_le c
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ q (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right s (pow_nonneg p.le m)).trans
    ((pow_succ' _ m).symm.le.trans ((tower_raise (by omega) (by decide) (by omega)).trans c))

theorem pulse_noise (big : 120000000 ≤ t) (a : RootWindow t u) (dim : d ≤ t^71300000) :
    2*(10*(tower t 26268770)⁻¹) ≤ ((tower t 26239270)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower u 518560)⁻¹ ≤ ((tower t 26239270)⁻¹)^6 ∧
    (d:ℝ)^8*(tower u 518560)⁻¹ ≤ ((tower t 26239270)⁻¹)^3 := by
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
    (4*((t^124100000*2:ℕ):ℝ)^2)^2 * (tower t 10)⁻¹ ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have d : t^124100000*2 ≤ t^124100001 := by
    rw [pow_succ t 124100000]
    exact Nat.mul_le_mul_left _ (by omega)
  have k : 124100001 ≤ t^2 := ((by omega : 124100001 ≤ 2*t).trans ((Nat.mul_le_mul_right t (by omega : 2 ≤ t)).trans_eq (sq t).symm))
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
    Pace.Sketch.PulseCut u (finrank ℝ E) (finrank ℝ Q) (t^10) (t^124100000) 2 (t^63000000)
      (power t 400000000) (tower t 26239270)⁻¹ (tower t 10)⁻¹ (10*(tower t 26268770)⁻¹) := by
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

def reachLong (t : ℕ) (η : ℝ) : ℕ := 2^(t^26239937)*reachField η (tower t 26268770)

theorem pulse_span (big : 120000000 ≤ t) :
    3*(16^(t^10+1)*reachLong t a)*(t^124100000*2) ≤
      2^(t^26268770)*reachField a (tower t 26268770) := by
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have p₀ : 3 ≤ (2:ℕ)^(t^26239937) := by
    exact (by decide : 3 ≤ (2:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) ((by omega : 2 ≤ t).trans
      (Nat.le_self_pow (by decide) t)))
  have p₁ : 16^(t^10+1) ≤ (2:ℕ)^(t^26239937) := by
    rw [show (16:ℕ)=2^4 by decide,← pow_mul]
    have y : 0 < t^10 := by positivity
    have e := Nat.mul_le_mul_right (t^10) (by omega : 8 ≤ t)
    rw [← pow_succ'] at e
    change 8*t^10 ≤ t^11 at e
    exact Nat.pow_le_pow_right (by decide) ((by omega : 4*(t^10+1) ≤ t^11).trans
      (Nat.pow_le_pow_right tp (by decide)))
  have p₂ : t^124100000*2 ≤ (2:ℕ)^(t^26239937) := by
    have d := (Nat.mul_le_mul_left (t^124100000) (by omega : 2 ≤ t)).trans_eq
      (pow_succ _ _).symm
    have l := poly_under big d (((by omega : 124100001 ≤ 2*t).trans ((Nat.mul_le_mul_right t (by omega : 2 ≤ t)).trans_eq (sq t).symm))) (by decide : 3 ≤ 26239937)
    unfold tower at l
    exact_mod_cast l
  unfold reachLong
  refine (Nat.mul_le_mul (Nat.mul_le_mul p₀ (Nat.mul_le_mul_right _ p₁)) p₂).trans ?_
  have v := tower_raise h (by decide : 26239937 < 26268770) (by omega : 4 ≤ t)
  unfold tower at v
  have w : ((2:ℕ)^(t^26239937))^4 ≤ 2^(t^26268770) := by exact_mod_cast v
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
    {a : Mark E} (h : a ∈ law.atoms) : a.2 ∈ D^reachField η (tower t 26268770) := by
  obtain ⟨q,short,le⟩ := m.short
  obtain ⟨k,w⟩ := mem_marks.mp (short h)
  exact pow_subset_pow_right one (k.trans le) w

theorem FieldData.pulse_pack (z : FieldData t p s B J K η) :
    SmallPacking ((relatives s B)^(3*(16^(t^10+1)*reachLong t η)))
      (t^124100000) 2 (10*(tower t 26268770)⁻¹) := by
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
    (lo : (tower t 26239270)⁻¹ ≤ ‖offset X‖)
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
    (Nat.le_mul_of_pos_left _ (show 0 < (2:ℕ)^(t^26239937) by positivity)) (m.atom (rel_one z.ne) ha)

theorem FieldDesign.off_difference (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (mem : X⁻¹*Y ∈ (relatives s B)^reachLong t η)
    (lo : (tower t 26239270)⁻¹ ≤ ‖op Y-op X‖)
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

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
