/- Growth project. The last two descents. Apache-2.0. -/
module
public import PowerGap.UniformDetector
public import PowerGap.UniformDigit
public import PowerGap.ConjugateMoments
public import PowerGap.DiscGood
public import PowerGap.DiscOrders
public import PowerGap.DiscReturnRadius
public import PowerGap.PowerQuiet
public import PowerGap.RankAllowance

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
section
open Sketch.Spectrum Sketch
open scoped Classical

variable {H M q r t : ℕ} {a b : ℝ}

private theorem vary_weighted_step {j s : ℕ}
    (rr : r ≤ M) (h : q ∣ (j+1)*s ∨ s = M)
    (sp : 0 < s) (qp : 0 < q) (hp : 0 ≤ a) (bp : 0 ≤ b)
    (step : s*b ≤ r*a) :
    q*b ≤ ((q:ℝ)+r*(q.gcd (j+1):ℝ))*a := by
  rw [add_mul]
  rcases h with h|hs
  · have z := gcd_charge qp sp h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have z' : (q:ℝ) ≤ q.gcd (j+1)*(s:ℝ) := by exact_mod_cast z
    calc
      _ ≤ (q.gcd (j+1)*(s:ℝ))*b := mul_le_mul_of_nonneg_right z' bp
      _ ≤ _ := by
        rw [mul_assoc,mul_comm (r:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left step (by positivity)
  · subst M
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h' : (r:ℝ) ≤ s := by exact_mod_cast rr
    have l := step.trans (mul_le_mul_of_nonneg_right h' hp)
    exact mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left l (by exact_mod_cast sp : (0:ℝ) < s)) (by positivity)

set_option exponentiation.threshold 25000000

theorem vary_weighted_total {L : ℕ} {W : ℕ → ℝ} {S : ℕ → ℕ} (big : 6000001 ≤ t) (scale : Growth.VariableOrder.threshold H ≤ t)
    (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M) (cap : r ≤ t^H)
    (hp : 0 ≤ a) (wp : ∀ j ∈ range L, 0 ≤ W j)
    (sp : ∀ j ∈ range L, 0 < S j)
    (order : ∀ j ∈ range L, q ∣ (j+1)*S j ∨ S j = M)
    (gain : ∀ j ∈ range L, (S j:ℝ)*W j ≤ (r:ℝ)*(t*a)) :
    ∑ j ∈ range L, W j ≤ (L:ℝ)*((t:ℝ)^313*a) := by
  have tp : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have tp' : (1:ℝ) ≤ t := one_le_two.trans tp
  have t1 : (1:ℝ) ≤ (t:ℝ)^311 := one_le_pow₀ tp'
  have charge : 1+(t:ℝ)^311 ≤ (t:ℝ)^312 := by
    rw [show (312:ℕ) = 311+1 from rfl,pow_succ _ 311]
    exact (add_le_add_left t1 _).trans (by rw [← mul_two]; gcongr)
  have gc : ∑ j ∈ range L, (q.gcd (j+1):ℝ) ≤ q.divisors.card*(L:ℝ) := by
    exact_mod_cast gcd_total qp L
  have pr : (r:ℝ)*q.divisors.card ≤ (t:ℝ)^311*q := by
    have v : (r:ℝ)*q.divisors.card ≤ (t:ℝ)*q := by
      exact_mod_cast Growth.VariableOrder.clipped scale qp rq cap
    exact v.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ tp' (by decide)) (by positivity))
  apply le_of_mul_le_mul_left _ (by exact_mod_cast qp : (0:ℝ) < q)
  rw [mul_sum]
  refine (sum_le_sum fun j h => vary_weighted_step rm (order j h)
    (sp j h) qp (mul_nonneg (by positivity) hp) (wp j h) (gain j h)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  calc
    _ ≤ ((L:ℝ)*q+r*(q.divisors.card*(L:ℝ)))*(t*a) := by gcongr
    _ = ((L:ℝ)*q+(r*q.divisors.card:ℝ)*L)*(t*a) := by rw [mul_assoc (r:ℝ)]
    _ ≤ ((L:ℝ)*q+((t:ℝ)^311*q)*L)*(t*a) := by gcongr
    _ = (q:ℝ)*L*(1+(t:ℝ)^311)*(t*a) := by ring
    _ ≤ (q:ℝ)*L*(t:ℝ)^312*(t*a) := by gcongr
    _ = _ := by rw [show (313:ℕ) = 312+1 from rfl,pow_succ _ 312]; ring

variable {A : ℕ → Prop} {W : ℕ → ℝ} {L : ℕ}

theorem vary_stable_powers (big : 6000001 ≤ t) (scale : Growth.VariableOrder.threshold H ≤ t) (mp : 0 < M) (ms : M ≤ t^H)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1))^2 ≤ (L:ℝ)*((t:ℝ)^313*(W k)^2) := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (k*i)) mp step
  refine vary_weighted_total (S := fun j => localOrder A M (k*(j+1))) big scale qp rq
    (local_bound A M k) ((local_bound A M k).trans ms) (sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  · intro j hj
    have a := gain j ((mem_range.mp hj).trans_le le)
    rw [quality,quality,mul_left_comm (t:ℝ)] at a
    exact a

theorem vary_quiet_powers (big : 6000001 ≤ t) (scale : Growth.VariableOrder.threshold H ≤ t) (mp : 0 < M)
    (ms : M ≤ t^H) (le : L ≤ M)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ i ≤ M*M, ∀ j < i, A (1*i) → A (1*j) → A (1*(i-j)))
    (gain : ∀ j, 0 < j → j ≤ M → quality A W M j ≤ (t:ℝ)^3) :
    ∑ j ∈ range L, W (1*(j+1))^2 ≤ (t:ℝ)^315 := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (1*i)) mp step
  have hm : 0 < (M:ℝ) := by exact_mod_cast mp
  let a := (t:ℝ)^2 / M
  have ap : 0 ≤ a := by unfold a; positivity
  have e : (localOrder A M 1:ℝ)*(t*a) = (t:ℝ)^3 := by
    rw [initial_order clear]
    unfold a
    field_simp
  have m : (M:ℝ)*((t:ℝ)^313*a) = (t:ℝ)^315 := by
    unfold a
    rw [mul_left_comm,← mul_div_assoc,mul_div_cancel_left₀ _ hm.ne',← pow_add]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (by positivity)).trans_eq m)
  refine vary_weighted_total (S := fun j => localOrder A M (1*(j+1))) big scale qp rq
    (local_bound A M 1) ((local_bound A M 1).trans ms) ap
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  intro j hj
  change quality A W M (1*(j+1)) ≤ (localOrder A M 1:ℝ)*(t*a)
  rw [e,one_mul]
  exact gain _ (by omega) ((mem_range.mp hj).trans_le le)

theorem vary_loud_quality (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^H)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j) :
    ∃ k, 0 < k ∧ k ≤ M^(H+1) ∧ quality A W M 1 ≤ quality A W M k ∧
      (t:ℝ)^3 ≤ quality A W M k ∧
      ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k := by
  obtain ⟨j,h,d,m⟩ := high
  obtain ⟨i,b,f⟩ := exists_max_image (Icc 1 M) (quality A W M)
    ⟨j,mem_Icc.mpr ⟨h,d⟩⟩
  obtain ⟨ip,im⟩ := mem_Icc.mp b
  let g := fun r => quality A W M (i*r)
  have tp : (1:ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have good : (t:ℝ)^3 ≤ g 1 := by
    unfold g
    rw [mul_one]
    exact m.trans (f j (mem_Icc.mpr ⟨h,d⟩))
  have cap (k : ℕ) : g k ≤ (t:ℝ)^H :=
    (quality_le _ _ _ _ (unit _).1 (unit _).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,l,z⟩ := local_maximum (by omega : 2 ≤ t) mp
    ((one_lt_pow₀ tp (by decide : (3:ℕ) ≠ 0)).trans_le good) cap
  refine ⟨i*k,Nat.mul_pos ip kp,(Nat.mul_le_mul im km).trans_eq (pow_succ' _ _).symm,?_,
    good.trans l,fun a q => ?_⟩
  · have v := f 1 (mem_Icc.mpr ⟨le_rfl,mp⟩)
    unfold g at l
    rw [mul_one] at l
    exact v.trans l
  rw [mul_assoc]
  exact z a q

end

variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! An allowance of degree six thousand for the projected sum of squares. -/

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

theorem light_six (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^8750) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^8750 ≤ (t:ℝ)^(100*Θ.u) := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^8750)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by (have := Θ.shape; omega))
  have b : dR E*(t:ℝ)^(100*Θ.u) ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

theorem light_complement (s : ProbeSpace t)
    (g : (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E) :
    dR E-realTr P.starProjection ≤ 1/10^24/4*dR E := by
  have p : (4:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 4*10^24 ≤ t)
  have h : (4:ℝ)*10^24 ≤ (t:ℝ)^70000 := p.trans
    (le_self_pow₀ (by linarith only [p]) (by decide))
  rcases le_total 0 (dR E-realTr P.starProjection) with l|l
  · linarith only [g,mul_le_mul_of_nonneg_left h l]
  exact l.trans (mul_nonneg (by norm_num) (dR_nonneg E))

end

/-! A polynomial number of powers inside one increment of the height index. -/

section
open Sketch
variable {o : ℕ}
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def orderCap (t o : ℕ) := t^(o+o)
def orderTime (t o : ℕ) := orderCap t o ^ (165000*Θ.v+1)

theorem order_small (big : 120000000 ≤ t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) : orderCap t o ≤ t^(165000*Θ.v) := by
  rw [orderCap]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem order_bound (big : 120000000 ≤ t) (scope : ProbeSpace t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) {i r : ℕ} (lo : 3 ≤ j) (v : j < k)
    (u : r ≤ orderTime t o) (h : i ≤ orderCap t o*orderCap t o) (n : ℕ) :
    r*i*(heightN t j*n) ≤ heightN t k*n := by
  have e := Nat.mul_le_mul u h
  rw [orderTime,orderCap,← pow_mul,← pow_add,← pow_add] at e
  refine move_index big lo v e ?_ n
  have := scope.2.2.trans (Nat.log_le_self _ _)
  rw [← mul_two (o+o),← mul_add,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

end

/-! The difference property for returns on each tested progression. -/

section
open Sketch
variable {o : ℕ}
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

def returns (J : E →L[ℝ] E) (X : Rot E) (i : ℕ) := 1/100 < bias J (X^i)
def strength (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :=
  |tau (P.starProjection*op (X^i))|

omit [DecidableEq (Rot E)] in
theorem strength_unit [Nontrivial E] (P : Submodule ℝ E) (X : Rot E) (i : ℕ) :
    0 ≤ strength P X i ∧ strength P X i ≤ 1 :=
  ⟨abs_nonneg _,(tau_bound _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (norm_op _)))⟩

omit [FiniteDimensional ℝ E] in
theorem power_progression (big : 120000000 ≤ t) (scope : ProbeSpace t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) (h : k ≤ orderCap t o*orderCap t o) :
    X^(r*k) ∈ normalRange D T q (heightN t (j+1)*n) :=
  range_le one (order_bound big scope valid lo (by omega) u h n) (range_pow one x _)

omit [FiniteDimensional ℝ E] in
theorem power_inside (big : 120000000 ≤ t) (scope : ProbeSpace t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) :
    X^r ∈ normalRange D T q (heightN t (j+1)*n) := by
  have p : 0 < orderCap t o := pow_pos (by omega : 0 < t) _
  simpa only [mul_one] using power_progression big scope valid one x lo u
    (show 1 ≤ orderCap t o*orderCap t o from Nat.mul_pos p p)

theorem HighLaw.step [Nontrivial E] (h : HighLaw D T J t n q) (s : ScalarList J K)
    (big : 120000000 ≤ t) (scope : ProbeSpace t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t l*n)) (lo : 3 ≤ l) (hi : l ≤ (2400*Θ.u))
    (u : r ≤ orderTime t o) :
    ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (r*i) → returns J X (r*j) → returns J X (r*(i-j)) := by
  intro i e j f a b
  have w (k : ℕ) (d : k ≤ orderCap t o*orderCap t o) (hit : returns J X (r*k)) :
      1-bias J (X^(r*k)) ≤ (1/100)^2 :=
    (h _ (range_le one (Nat.mul_le_mul_right n (height_le big (by have := Θ.shape;omega : l+1 ≤ (3000*Θ.u))))
      (power_progression big scope valid one x lo u d)) hit).trans (by norm_num)
  have v : 1-bias J ((X^(r*j))⁻¹) ≤ (1/100)^2 := by
    rw [bias_reverse s]
    exact w j (f.le.trans e) b
  have g := bias_step s (by norm_num) le_rfl (w i e a) v
  rw [show X^(r*i)*(X^(r*j))⁻¹ = X^(r*(i-j)) by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,← mul_add,Nat.sub_add_cancel f.le]] at g
  exact g

end

/-! A first alternative for the trace sum or a power of high stable quality. -/

section
open Sketch
variable {o : ℕ}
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

open Sketch.Spectrum

def GoodPower (J : E →L[ℝ] E) (P : Submodule ℝ E) (X : Rot E) (t k o : ℕ) :=
  let f := quality (returns J X) (strength P X) (orderCap t o)
  0 < k ∧ k ≤ orderTime t o ∧ f 1 ≤ f k ∧ ((t:ℝ))^3 ≤ f k ∧
    ∀ j < orderCap t o, f (k*(j+1)) ≤ (t:ℝ)*f k

omit [FiniteDimensional ℝ E] in
theorem power_base (big : 120000000 ≤ t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) (d : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t) :
    6000001 ≤ t ∧ Growth.VariableOrder.threshold (165000*Θ.v) ≤ t ∧ 0 < orderCap t o ∧ orderCap t o ≤ t^(165000*Θ.v) :=
  ⟨by omega,d,pow_pos (by omega : 0 < t) _,order_small big valid⟩

theorem power_choice [Nontrivial E] (big : 120000000 ≤ t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v))
    (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t) (clear : ¬ Resonance J (t^(o+o)) X)
    (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (1*i) → returns J X (1*j) → returns J X (1*(i-j))) (P : Submodule ℝ E) :
    (∑ j ∈ range (orderCap t o), strength P X (1*(j+1))^2 ≤ (t:ℝ)^8505) ∨
      ∃ k, GoodPower J P X t k o := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  by_cases g : ∃ j, 0 < j ∧ j ≤ orderCap t o ∧
      (t:ℝ)^3 ≤ quality (returns J X) (strength P X) (orderCap t o) j
  · exact Or.inr (vary_loud_quality b p (order_small big valid) (strength_unit P X) g)
  push Not at g
  have l := vary_quiet_powers (A:=returns J X) (W:=strength P X) b d p m le_rfl
    (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩) s (fun j a c => (g j a c).le)
  exact Or.inl (l.trans (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1:ℝ) ≤ t) (by decide)))

end

/-! A power of high quality preserves the trace, with no return at one or two. -/

section
open Sketch
variable {o : ℕ}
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

open Sketch.Spectrum

theorem GoodPower.strengths [Nontrivial E] (h : GoodPower J P X t k o)
    (big : 120000000 ≤ t) (clear : ¬ Resonance J (t^(o+o)) X) :
    strength P X 1 ≤ strength P X k ∧ invPower t o ≤ strength P X k ∧
      bias J (X^k) ≤ 1/100 ∧ bias J ((X^k)^2) ≤ 1/100 := by
  obtain ⟨_,_,u,v,_⟩ := h
  have m : 0 < (orderCap t o:ℝ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < t) _)
  have w : (3:ℝ) ≤ (t:ℝ)^3 := by
    exact_mod_cast ((by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide : 3 ≠ 0) t))
  have z : localOrder (returns J X) (orderCap t o) 1=orderCap t o :=
    initial_order (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩)
  unfold quality at u v
  rw [z] at u
  have r := (strength_unit P X k).1
  have l := (strength_unit P X k).2
  have d := w.trans v
  have a : 2 < localOrder (returns J X) (orderCap t o) k := by
    have f := d.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ r l))
    exact lt_of_lt_of_le (by decide : 2 < 3) (by exact_mod_cast f)
  have b := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (local_bound (returns J X) (orderCap t o) k)) (sq_nonneg (strength P X k))
  refine ⟨le_of_sq_le_sq (le_of_mul_le_mul_left (u.trans b) m) r,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ r
    apply le_of_mul_le_mul_left _ m
    unfold orderCap at m
    rw [sq (invPower t _),invPower_mul,invPower,power,orderCap,
      mul_inv_cancel₀ m.ne']
    exact le_trans (by norm_num : (1:ℝ) ≤ 3) (d.trans b)
  · have g := local_clear (by decide : 0 < 1) (lt_trans (by decide : 1 < 2) a)
    rw [mul_one] at g
    exact le_of_not_gt g
  rw [← pow_mul]
  exact le_of_not_gt (local_clear (by decide) a)

end

/-! Trace sums in the shorter window. -/

section
open Sketch
variable {o : ℕ}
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

open Sketch.Spectrum

theorem GoodPower.sum (h : GoodPower J P X t k o) (big : 120000000 ≤ t) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v))
    (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t) (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (k*i) → returns J X (k*j) → returns J X (k*(i-j)))
    (sm : strength P X k ≤ invPower t (37400*Θ.v)) :
    ∑ j ∈ range (t^(74800*Θ.v)), strength P X (k*(j+1))^2 ≤ (t:ℝ)^8505 := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  obtain ⟨_,_,_,_,g⟩ := h
  have l : t^(74800*Θ.v) ≤ orderCap t o := Nat.pow_le_pow_right (by omega : 0 < t) (by omega)
  have u := vary_stable_powers b d p m l s g
  have v : (↑(t^(74800*Θ.v):ℕ):ℝ)*(strength P X k)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) sm 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [sq,invPower_mul,invPower,power,show (37400*Θ.v)+(37400*Θ.v)=(74800*Θ.v) by (have := Θ.shape; omega),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < t) _).ne')]
  rw [mul_left_comm] at u
  exact u.trans ((mul_le_of_le_one_right (by positivity) v).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1:ℝ) ≤ t) (by decide)))

end

/-! Passing from the shifted sum to spectral lightness for the new word. -/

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

theorem shifted_total [Nontrivial E] (big : 120000000 ≤ t)
    (a : ∑ j ∈ range l, strength P X (k*(j+1))^2 ≤ (t:ℝ)^8505) :
    ∑ i ∈ range l, tau (P.starProjection*op ((X^k)^i))^2 ≤ (t:ℝ)^8750 := by
  have b : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have c : (1:ℝ) ≤ t := le_trans (by norm_num) b
  have m : (t:ℝ)^8505+1 ≤ (t:ℝ)^8750 := by
    refine le_trans ?_ (pow_le_pow_right₀ c (by decide : 8505+1 ≤ 8750))
    rw [pow_succ _ 8505]
    linarith only [one_le_pow₀ c (n:=8505),mul_le_mul_of_nonneg_left b
      (by positivity : 0 ≤ (t:ℝ)^8505)]
  have y : ∑ i ∈ range (l+1), strength P X (k*i)^2 ≤ (t:ℝ)^8750 := by
    rw [sum_range_succ']
    exact (add_le_add a (pow_le_one₀ (abs_nonneg _) (strength_unit P X _).2)).trans m
  rw [sum_range_succ] at y
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans y)
  simp only [strength,sq_abs,pow_mul,le_refl]

theorem shifted_light [Nontrivial E] (big : 120000000 ≤ t) (s : ProbeSpace t)
    (g : (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E)
    (high : t^(indexDim-160*Θ.u) < finrank ℝ E) (m : j ≤ (indexDim-160*Θ.u))
    (a : ∑ i ∈ range (t^j), strength P X (k*(i+1))^2 ≤ (t:ℝ)^8505) :
    LightAt (X^k) t j :=
  light_six s (pow_pos (by omega : 0 < t) _)
    ((Nat.pow_le_pow_right (by omega) m).trans high.le) le_rfl
    (light_complement s g) (shifted_total big a)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The alternatives after power balancing on the chosen summand. -/

section
open Sketch
variable {o cap : ℕ}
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

open Sketch.Spectrum

def PowerOptions (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q l k o : ℕ) : Prop :=
  ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), invPower t k ≤ |tau (P.starProjection*op Y)| ∧
    (LightAt Y t (o+o) ∨ (invPower t o ≤ |tau (P.starProjection*op Y)| ∧
      LightAt Y t (74800*Θ.v)) ∨ (invPower t (37400*Θ.v) ≤ |tau (P.starProjection*op Y)| ∧
        bias J Y ≤ 1/100 ∧ bias J (Y^2) ≤ 1/100))

theorem Signal.balance [Nontrivial E] (w : Signal D T J P t n q l k o)
    (h : HighLaw D T J t n q) (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (one : 1 ∈ D) (high : t^(indexDim-160*Θ.u) < finrank ℝ E) (lo : 3 ≤ l) (hi : l ≤ (2400*Θ.u)) (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v)) :
    PowerOptions D T J P t n q l k o := by
  obtain ⟨X,x,r,a⟩ := w
  have p : 0 < orderTime t o := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c {r : ℕ} (le : r ≤ orderTime t o) := h.step s big g valid one x lo hi le
  rcases power_choice big valid base r (c (r:=1) p) P with small|⟨i,b⟩
  · refine ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l ≤ l+1))) x,
      a,Or.inl ?_⟩
    have f := shifted_light big g v.trace high (by have := Θ.shape;omega : (o+o) ≤ (indexDim-160*Θ.u)) small
    rwa [pow_one] at f
  obtain ⟨d,e,f,m⟩ := b.strengths big r
  rw [strength,pow_one] at d
  have ip : i ≤ orderTime t o := b.2.1
  refine ⟨X^i,power_inside big g valid one x lo ip,a.trans d,Or.inr ?_⟩
  rcases le_total (strength P X i) (invPower t (37400*Θ.v)) with y|y
  · exact Or.inl ⟨e,shifted_light big g v.trace high (by (have := Θ.shape; omega)) (b.sum big valid base (c ip) y)⟩
  exact Or.inr ⟨y,f,m⟩

end

/-! The trace and spread assertion needed in the remaining range. -/

section
open Sketch
variable {o cap : ℕ}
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

def SpreadStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ (4000*Θ.u) → ∀ X ∈ normalRange D T q (heightN t l*n), TwoTraces J X →
    ∀ k ≤ (37400*Θ.v), invPower t k ≤ |tau (P.starProjection*op X)| →
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), LightAt Y t (97900*Θ.v) ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op Y)|

theorem Signal.grow (h : Signal D T J P t n q l k o) (one : 1 ∈ D)
    (big : 120000000 ≤ t) (m : l ≤ j) : Signal D T J P t n q j k o := by
  obtain ⟨X,x,w,v⟩ := h
  exact ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big m)) x,w,v⟩

theorem Advance.output (h : Advance D T J P t n q j w o cap)
    (r : 3 ≤ l) (h₁ : l ≤ (2200*Θ.u)) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ (250000*Θ.v))
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ cap) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m o := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

theorem trace_min {k j t : ℕ} {x : ℝ} (u : invPower t k ≤ x)
    (v : invPower t j ≤ x) : invPower t (min k j) ≤ x := by
  rcases le_total k j with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

end

/-! A deterministic bound for the next trace in every branch. -/

section
open Sketch
variable {o cap : ℕ}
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

theorem PowerOptions.next (u : PowerOptions D T J P t n q l k o)
    (adv : Advance D T J P t n q (o+o) w o cap)
    (peak : Advance D T J P t n q (97900*Θ.v) (122540*Θ.v) o cap)
    (mid : Advance D T J P t n q (74800*Θ.v) (91080*Θ.v) o cap) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ (2000*Θ.u)) (e : k ≤ (250000*Θ.v)) (h : m ≤ cap)
    (r : Growth.Uniform.feasible Θ.u Θ.v k o w m) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m o := by
  obtain ⟨X,x,b,c⟩ := u
  have sh := Θ.shape
  obtain ⟨d,f,y,g'⟩ := r
  have g : m=0 ∨ 4 ≤ m := by omega
  rcases c with c|⟨v,c⟩|⟨v,b₁,b₂⟩
  · obtain ⟨k₁,k₂⟩ := adv.output (by omega) (by omega) x c e b g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  · have q₁ : min k o ≤ (250000*Θ.v) := by omega
    obtain ⟨k₁,k₂⟩ := mid.output (by omega) (by omega) x c q₁ (trace_min b v) g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  have s : TwoTraces J X := by
    refine ⟨b₁.trans (by norm_num),?_⟩
    rw [bias,map_pow] at b₂
    exact b₂.trans (by norm_num)
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k (37400*Θ.v))
    (by omega) (trace_min b v)
  have q₂ : min k (37400*Θ.v)+min k (37400*Θ.v)+1000 ≤ (250000*Θ.v) := by omega
  have q₃ : (min k (37400*Θ.v)+min k (37400*Θ.v)+1000)+(min k (37400*Θ.v)+min k (37400*Θ.v)+1000)+1001
      ≤ (122540*Θ.v)+m := by omega
  exact peak.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end

/-! Termination of the iteration, given the high-bias rule and the spreading estimate. -/

section
open Sketch
variable {o cap : ℕ}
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

def Advances (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q o w cap : ℕ) : Prop :=
  Advance D T J P t n q (o+o) w o cap ∧
  Advance D T J P t n q (97900*Θ.v) (122540*Θ.v) o cap ∧
  Advance D T J P t n q (74800*Θ.v) (91080*Θ.v) o cap

theorem Advances.moves [Nontrivial E] (a : Advances D T J P t n q o w cap)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (one : 1 ∈ D) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (valid : (37400*Θ.v) ≤ o ∧ o ≤ (82500*Θ.v))
    (budget : cap ≤ (250000*Θ.v)) (low : l ≤ 1000*Θ.u) :
    Growth.Uniform.AtLengths Θ.u Θ.v o w cap l
      (fun y k => 3 ≤ y ∧ Signal D T J P t n q y k o) := by
  have sh := Θ.shape
  intro y k hi x c m u r
  obtain ⟨lo,z⟩ := c
  have b := z.balance h s v big g base one high lo (by omega) valid
  obtain ⟨d,f⟩ := b.next a.1 a.2.1 a.2.2 p one big lo (by omega) (x.trans budget) u r
  exact ⟨by omega,by omega,f⟩

theorem Advances.no_first [Nontrivial E]
    (a : Advances D T J P t n q (82500*Θ.v) (Growth.Uniform.fast Θ.u Θ.v) (220000*Θ.v-105600*Θ.u))
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (one : 1 ∈ D) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (start : Signal D T J P t n q 100 (220000*Θ.v-105600*Θ.u) (82500*Θ.v)) : False := by
  have sh := Θ.shape
  have move := a.moves h p s v big g base one high (by omega) (by omega) (by omega : 100 ≤ 1000*Θ.u)
  exact Growth.Uniform.initial_impossible (by omega) sh.2.1 sh.2.2.1 move
    (k:=(220000*Θ.v-105600*Θ.u)) (by unfold Growth.Uniform.E; omega) ⟨by decide,start⟩

theorem Advances.no_late [Nontrivial E]
    (a : Advances D T J P t n q (48950*Θ.v) (122540*Θ.v) (118800*Θ.v))
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (one : 1 ∈ D) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (lo : 3 ≤ l) (hi : l ≤ 1000*Θ.u) (cost : k ≤ 118800*Θ.v)
    (start : Signal D T J P t n q l k (48950*Θ.v)) : False := by
  have sh := Θ.shape
  have move := a.moves h p s v big g base one high (by omega) (by omega) hi
  exact Growth.Uniform.late_impossible (by omega) sh.2.1 sh.2.2.1 move cost ⟨lo,start⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A fixed number of steps suffices to take the bias below one per cent. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem deficit_limit : 1 < (201/200:ℝ)^20000*(1/10^28) := by
  have a : (2:ℝ) ≤ (201/200:ℝ)^200 := by norm_num
  have k := pow_le_pow_left₀ (by norm_num) a 100
  rw [← pow_mul] at k
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2^100*(1/10^28))
    (mul_le_mul_of_nonneg_right k (by norm_num))

theorem deficit_step (lo : 1/100 < a) (hi : 1/10^28 ≤ 1-a) (step : b ≤ a^2+1/10^40) :
    (201/200)*(1-a) ≤ 1-b := by
  have p := mul_nonneg (sub_nonneg.mpr lo.le) (le_trans (by norm_num) hi)
  linarith only [p,hi,step]

theorem deficit_base (i : ℕ) : (1:ℝ)/10^28 ≤ (201/200)^i*(1/10^28) :=
  le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

end

/-! Iterating the short commutator step until the trace is small. -/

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

def SquareStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ l, (3000*Θ.u) ≤ l → l ≤ (3500*Θ.u) → ∀ X ∈ normalRange D T q (heightN t l*n),
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), SquaresBias 2 (1/10^40) J X Y

theorem SquareStep.descend (s : SquareStep D T J t n q)
    (x : X ∈ normalRange D T q (heightN t (3000*Θ.u)*n)) (a : 1/100 < bias J X)
    (d : 1/10^28 ≤ 1-bias J X) :
    ∃ i ≤ 20000, ∃ Y ∈ normalRange D T q (heightN t ((3000*Θ.u)+i)*n),
      1/20000 ≤ bias J Y ∧ bias J Y ≤ 1/100 := by
  by_contra! bad
  have sh := Θ.shape
  have induct (i : ℕ) (h : i ≤ 20000) :
      ∃ Y ∈ normalRange D T q (heightN t ((3000*Θ.u)+i)*n),
        1/100 < bias J Y ∧ (201/200)^i*(1/10^28) ≤ 1-bias J Y := by
    induction i with
    | zero => exact ⟨X,x,a,by rw [pow_zero,one_mul]; exact d⟩
    | succ i ih =>
      obtain ⟨Y,y,b,c⟩ := ih (by omega)
      obtain ⟨Z,z,v⟩ := s _ (by omega) (by omega) Y y
      have g : 1/20000 ≤ bias J Z := by
        linarith only [v.lower,pow_le_pow_left₀ (by norm_num) b.le 2]
      refine ⟨Z,z,bad (i+1) h _ z g,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 201/200)).trans
        (deficit_step b ((deficit_base _).trans c) v.upper)
  obtain ⟨Y,_,_,b⟩ := induct 20000 le_rfl
  exact deficit_limit.not_ge (b.trans (sub_le_self _ (norm_nonneg _)))

end

/-! Projected trace after one more squaring. -/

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

theorem Shield.strong [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (a : 1/20000 ≤ bias J X)
    (g : SquaresBias 2 (1/10^40) J X Y) :
    invPower t 2 ≤ |tau (P.starProjection*op Y)| := by
  have b : 6000001 ≤ t := by omega
  have u : invPower t 2 ≤ 1/10^15 := by
    have y : (120000000:ℝ) ≤ t := by exact_mod_cast big
    rw [invPower,power,Nat.cast_pow]
    exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) y 2)).trans (by norm_num)
  have e := corner_error v.rk (by omega) (op Y)
  rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,tau_comm (op Y)] at e
  have h : |tau (op Y)-tau (P.starProjection*op Y)| ≤ invPower t 2 := by
    refine (e.trans (mul_le_of_le_one_right (by positivity) (norm_op Y))).trans ?_
    rw [← Nat.cast_pow]
    exact invPower_mono b (by decide : 2 ≤ 70000)
  linarith only [u,g.real,(abs_le.mp h).2,pow_le_pow_left₀ (by norm_num) a 2,
    le_abs_self (tau (P.starProjection*op Y))]

theorem SquareStep.high [Nontrivial E] (s : SquareStep D T J t n q)
    (a : Amplify D T P t n q H (97900*Θ.v) (122540*Θ.v)) (v : Shield D t n q Q P)
    (p : SpreadStep D T J P t n q) (o : 1 ∈ D) (big : 120000000 ≤ t) :
    HighLaw D T J t n q := by
  have sh := Θ.shape
  intro X x k
  by_contra! bad
  obtain ⟨i,u,Y,y,b,c⟩ := s.descend x k bad.le
  obtain ⟨Z,z,f⟩ := s _ (by omega) (by omega) Y y
  obtain ⟨V,h,g,l⟩ := p _ (by omega) (by omega) Z z (f.second c) 2 (by (have := Θ.shape; omega)) (v.strong big b f)
  have r := range_le o (Nat.mul_le_mul_right n
    (height_le big (by omega : (3000*Θ.u)+i+1+1 ≤ (5000*Θ.u)))) h
  exact (a.excludes r g (by (have := Θ.shape; omega) : 2+2+1000 ≤ (250000*Θ.v)) (by (have := Θ.shape; omega))).not_ge l

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! An integral base adapted to the dimension of the surviving block. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Adjusted (t d u : ℕ) : Prop where
  big : 120000000 ≤ t
  low : t^Θ.v ≤ u^4
  high : u^25 ≤ t^(7*Θ.v)
  floor : u^2011799*t^(98200*Θ.v-1) ≤ d
  top : d ≤ u^2011799*t^(98200*Θ.v)

theorem fit_floor (g : ProbeSpace t) (big : 120000000 ≤ t) (p : 0 < x)
    (a : x^2011799*t^(98200*Θ.v) < d) :
    (x+1)^2011799*t^(98200*Θ.v-1) ≤ d := by
  have l : 2^2011799 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_trans (by decide : 2011799 ≤ 10^160) g.1)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine le_trans ?_ a.le
  have w := Nat.pow_le_pow_left (show x+1 ≤ x*2 by omega) 2011799
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [mul_pow,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  refine (Nat.mul_le_mul_right _ l).trans ?_
  rw [← pow_succ',Nat.sub_add_cancel (by have := Θ.shape;omega : 1 ≤ 98200*Θ.v)]

theorem fit_ceiling (big : 120000000 ≤ t) (f : u^2011799*t^(98200*Θ.v-1) ≤ d)
    (hi : d ≤ t^indexDim) : u^25 ≤ t^(7*Θ.v) := by
  have tp : 0 < t := by omega
  apply le_of_pow_le_pow_left₀ (by decide : (2011799:ℕ) ≠ 0) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos tp ((98200*Θ.v-1)*25))
  rw [← pow_mul, mul_comm 25, pow_mul, pow_mul t (98200*Θ.v-1), ← mul_pow]
  refine (Nat.pow_le_pow_left (f.trans hi) _).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right tp (by have := Θ.shape; omega)

theorem adjust (g : ProbeSpace t) (big : 120000000 ≤ t) (lo : t^(indexDim-160*Θ.u) < d)
    (hi : d ≤ t^indexDim) : ∃ u, Adjusted t d u := by
  have tp : 0 < t := by omega
  have m : ∃ x : ℕ, d ≤ x^2011799*t^(98200*Θ.v) := by
    exact ⟨d,(Nat.le_self_pow (by decide) d).trans
      (Nat.le_mul_of_pos_right _ (pow_pos tp _))⟩
  let u := Nat.find m
  have a : d ≤ u^2011799*t^(98200*Θ.v) := Nat.find_spec m
  have b : t^Θ.v < u^4 := by
    by_contra! e
    apply (Nat.pow_lt_pow_left lo (by decide : (4:ℕ) ≠ 0)).not_ge
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [mul_pow,← pow_mul,mul_comm 2011799,pow_mul]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right tp (by have := Θ.shape;omega)
  have c : 0 < u-1 := by
    have v := Nat.le_self_pow (by have := Θ.shape;omega : Θ.v ≠ 0) t
    by_contra! y
    have z := Nat.pow_le_pow_left (by omega : u ≤ 1) 4
    rw [one_pow] at z
    omega
  have f : (u-1)^2011799*t^(98200*Θ.v) < d :=
    lt_of_not_ge (Nat.find_min m (show u-1 < u by omega))
  have r := fit_floor g big c f
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at r
  exact ⟨u,big,b.le,fit_ceiling big r hi,r,a⟩

end

/-! The adjusted base gives room for the existing moment estimates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.up (a : Adjusted t d u) (h : (7*Θ.v)*i ≤ 25*j) : u^i ≤ t^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_comm i,pow_mul,← pow_mul t j 25]
  refine (Nat.pow_le_pow_left a.high _).trans ?_
  rw [← pow_mul,mul_comm j]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.down (a : Adjusted t d u) (h : 4*i ≤ Θ.v*j) : t^i ≤ u^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul, mul_comm i, ← pow_mul u j, mul_comm j, pow_mul u]
  refine le_trans ?_ (Nat.pow_le_pow_left a.low _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.huge (a : Adjusted t d u) : 6000001 ≤ u := by
  have h := a.down (by have := Θ.shape;omega : 4*1 ≤ Θ.v*1)
  rw [pow_one,pow_one] at h
  exact (show 6000001 ≤ t by have := a.big; omega).trans h

theorem Adjusted.dim (a : Adjusted t d u) : d ≤ u^3000001 := by
  refine a.top.trans ((Nat.mul_le_mul_left _
    (a.down (by (have := Θ.shape; omega) : 4*(98200*Θ.v) ≤ Θ.v*988202))).trans ?_)
  rw [← pow_add]

theorem Adjusted.floor_log (a : Adjusted t d u) : 2300000 ≤ Nat.log u d := by
  apply Nat.le_log_of_pow_le (by have := a.huge; omega)
  refine le_trans ?_ a.floor
  rw [show 2300000=2011799+288201 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.up (by (have := Θ.shape; omega)))

theorem Adjusted.dim_pos (a : Adjusted t d u) : 0 < d := by
  have h : 0 < t := by have := a.big;omega
  have b : 0 < u := by have := a.huge;omega
  exact lt_of_lt_of_le (by positivity) a.floor

theorem Adjusted.top_log (a : Adjusted t d u) : Nat.log u d ≤ 2500000 := by
  apply le_of_not_gt
  intro k
  have h := Nat.pow_lt_pow_right (by have := a.huge;omega : 1 < u) k
  refine h.not_ge ((Nat.pow_log_le_self u a.dim_pos.ne').trans (a.top.trans ?_))
  rw [show 2500000=2011799+488201 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.down (by (have := Θ.shape; omega)))

end

/-! Two-sided estimates for the order of the design in the adjusted base. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.order_low (a : Adjusted t d u) : t^(98199*Θ.v) ≤ Pace.Sketch.momentOrder u d := by
  have y := a.huge
  have p := a.floor_log
  have q := a.top_log
  have k : Nat.log u d+1 ≤ 2011799+(Pace.Sketch.powerLength u d+20)+2 := by
    unfold Pace.Sketch.powerLength
    omega
  have b := a.floor.trans ((Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le.trans
    (Nat.pow_le_pow_right (by omega) k))
  rw [pow_add u (2011799+(Pace.Sketch.powerLength u d+20)) 2,pow_add u 2011799 (Pace.Sketch.powerLength u d+20),mul_assoc] at b
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2)
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left b (pow_pos (by omega) _))
  refine (Nat.mul_le_mul_left _ (a.up (by (have := Θ.shape; omega) : 7*Θ.v*2 ≤ 25*(Θ.v-1)))).trans ?_
  rw [← pow_add,show (98199*Θ.v)+(Θ.v-1)=(98200*Θ.v-1) by omega]

theorem Adjusted.order_high (a : Adjusted t d u) : Pace.Sketch.momentOrder u d ≤ t^(98200*Θ.v) := by
  have y := a.huge
  have p := a.floor_log
  have k : 2011799+(Pace.Sketch.powerLength u d+20) ≤ Nat.log u d := by unfold Pace.Sketch.powerLength; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < u) 2011799)
  rw [Pace.Sketch.momentOrder,← pow_add]
  exact (Nat.pow_le_pow_right (by omega) k).trans ((Nat.pow_log_le_self _ a.dim_pos.ne').trans a.top)

theorem Adjusted.fee (a : Adjusted t d u) : (tower t (220000*Θ.v-1560*Θ.u))⁻¹ ≤ (tower u 518560)⁻¹ := by
  apply inv_anti₀ (tower_pos _ _)
  rw [← height_cast,← height_cast]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (a.up (by (have := Θ.shape; omega))))

end

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.tight (a : Adjusted t d u) : 2*(power u 2)⁻¹ ≤ 1/10^40 := by
  have b : 120000000 ≤ t := a.big
  have e : 2*10^40 ≤ u^2 := le_trans (by decide : 2*10^40 ≤ 120000000^52)
    ((Nat.pow_le_pow_left b _).trans (a.down (by (have := Θ.shape; omega))))
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos a.huge _) (by norm_num : (0:ℝ) < 10^40),
    one_mul,power]
  exact_mod_cast e

end

/-! The original law with the adjusted moment order. -/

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

theorem FieldDesign.adjusted (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) : Pace.Sketch.MomentLaw law u Q J K := by
  intro V v I _ r x y z w
  exact (m.test V ⟨v.left,v.right,v.fix⟩ (r.trans (a.order_high.trans
    (Nat.pow_le_pow_right (by have := a.big; omega) (by (have := Θ.shape; omega))))) x y z w).trans a.fee

theorem FieldDesign.diffs (m : FieldDesign t p D T J K Q law η)
    (one : 1 ∈ D) (sym : D⁻¹=D) {x : Mark E} (h : x ∈ (symLaw law).atoms) :
    x.2 ∈ D^(2*reachField η (tower t (220000*Θ.v-1360*Θ.u))) := by
  obtain ⟨k,u,l⟩ := m.short
  obtain ⟨b,c⟩ := mem_marks.mp (sym_short sym u h)
  exact pow_subset_pow_right one (b.trans (Nat.mul_le_mul_left 2 l)) c

theorem FieldDesign.short_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η) (g : ProbeSpace t)
    (a : Adjusted t (finrank ℝ E) u) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1) :
    ∃ w ∈ (symLaw law).atoms, GoodTrace 2 (1/(2*10^40)) (units4 J K) M N w.2 ∧
      GoodTrace 2 (1/(2*10^40)) (units4 J K) N M w.2⁻¹ := by
  have sh := Θ.shape
  have huge := g.large
  have tp : 0 < t := by omega
  have room := (Nat.le_self_pow (by omega : (indexDim-160*Θ.u) ≠ 0) t).trans high.le
  have small : 37 ≤ Pace.Sketch.momentOrder u (finrank ℝ E) :=
    (show 37 ≤ t by omega).trans ((Nat.le_self_pow (by omega) _).trans a.order_low)
  apply ShortBias.short_atom a.huge a.dim (m.adjusted a).sym (Pace.Sketch.reversible_sym _) s x z small
  · unfold dR
    have rank := m.rank
    have pos : 1 ≤ t^(indexDim-360*Θ.u) := pow_pos tp _
    have b : finrank ℝ Q + 1 ≤ 2*t^(indexDim-360*Θ.u) := by omega
    have h : 10^60*(finrank ℝ Q+1) ≤ finrank ℝ E := by
      refine (Nat.mul_le_mul_left _ b).trans ?_
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right _ (show 10^60*2 ≤ t by omega)).trans ?_
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right tp (by omega : (indexDim-360*Θ.u)+1 ≤ (indexDim-160*Θ.u))).trans high.le
    exact_mod_cast h
  · unfold dR
    exact_mod_cast (show 10^120 ≤ finrank ℝ E by omega)

end

/-! Cost of a commutator with a relative draw from the short law. -/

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

omit [FiniteDimensional ℝ E] in
theorem range_comm (big : 120000000 ≤ t) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (r : 0 < n) (h : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n)) (y : Y ∈ D^(2*q)) :
    ⁅X,Y⁆ ∈ normalRange D T q (heightN t (l+1)*n) := by
  have m := range_mul o x (range_act o sym (range_inv sym x) y)
  rw [commutatorElement_def,mul_assoc X Y,mul_assoc X (Y*X⁻¹)]
  refine range_le o ?_ m
  have w := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 6 ≤ 80000))
  rw [mul_assoc] at w
  have p := Nat.mul_pos (height_pos t l) r
  omega

end

/-! The squaring assertion follows from the existing field design. -/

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

theorem FieldDesign.square (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) :
    SquareStep (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  intro l h _ X x
  obtain ⟨w,r,c,b⟩ := m.short_rows g a z.high z.units (norm_op X)
    (show ‖adjoint (op X)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
  have y := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn (by have := Θ.shape;omega) x y,
    ShortBias.two_columns z.units (word_central z.left (in_range.mp x).1) (word_central z.left y) c b⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400


/-! The nonnegative harmonic mass on the truncated radial grid. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

structure WaveGrid (N m h k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ m
  low : 0 ≤ ρ
  high : ρ ≤ 1
  mid : 1/2 ≤ ρ^k
  quiet : Disc.Quiet N m h ρ (45*N)

def radial (N : ℕ) (ρ : ℝ) (i : ℕ) : ℂ := ρ*phase N i

def wave (N m : ℕ) (ρ : ℝ) (Y : Rot E) (i : ℕ) : ℝ :=
  1+(signal m Y (radial N ρ i)).re

theorem WaveGrid.size (s : WaveGrid N m h k ρ) : 0 < N := by
  have := s.quiet.extra
  omega

theorem WaveGrid.unit (s : WaveGrid N m h k ρ) (i : ℕ) : ‖radial N ρ i‖ = ρ := by
  rw [radial,norm_mul,phase_norm s.size,mul_one,Complex.norm_real,Real.norm_of_nonneg s.low]

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.total (s : WaveGrid N m h k ρ) (Y : Rot E) :
    ∑ i ∈ range N, wave N m ρ Y i = N := by
  have r := s.quiet.extra
  have l := congrArg Complex.re (return_cancel (h := 0) Y ρ (by simpa using
    (show m < N by omega) : (0+1)*m < N))
  simp only [pow_zero,mul_one,Complex.re_sum,Complex.zero_re] at l
  simp only [wave,radial,sum_add_distrib,l,sum_const,card_range,nsmul_eq_mul,mul_one,add_zero]

theorem signal_short (Y : Rot E) (m : ℕ) (a : ‖z‖ ≤ 1) : ‖signal m Y z‖ ≤ m := by
  have f := signal_trim Y (Nat.zero_le m) a
  simpa [signal_form] using f

theorem wave_bounds [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ) :
    0 ≤ wave N m ρ Y i ∧ wave N m ρ Y i ≤ 2*m := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  have b : ‖signal m Y z‖ ≤ m := signal_short _ _ a
  have n : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have p : (1:ℝ) ≤ m := by exact_mod_cast s.quiet.pos
  have l := real_half (b.trans (by linarith only [p,n] : (m:ℝ) ≤ 45*N))
    (mul_nonneg (by positivity) (pow_nonneg s.low _)) s.quiet.tiny
    (jump_unit Y s.quiet.pos u) e
  change 0 ≤ 1+(signal m Y z).re ∧ 1+(signal m Y z).re ≤ 2*m
  exact ⟨by linarith only [l], by linarith only [p,(Complex.re_le_norm _).trans b]⟩

end

/-! On costly directions, subtract the oscillatory term before summing. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

theorem wave_step (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1/4) (h : ℕ)
    (v₀ : 0 ≤ 1+z.re) (p : 0 ≤ c) (good : c ≤ 1 → ‖z‖ ≤ 1/36) :
    (if 2 < 1+z.re then 1+z.re else 0) ≤ (z*w^h).re+(2*h+2)*c+(1/2)^h := by
  rcases le_total c 1 with l|l
  · have a := good l
    have o : ¬ 2 < 1+z.re := by linarith only [(Complex.re_le_norm _).trans a]
    simp only [o,↓reduceIte]
    have m : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (jump_small a b e) _)
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans m)).1,
      show 0 ≤ (2*(h:ℝ)+2)*c by positivity]
  have y := (Complex.re_le_norm _).trans (jump_diff b (e.trans (by norm_num)) h)
  rw [Complex.sub_re] at y
  have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
  split
  · linarith only [y,v,show (0:ℝ) ≤ (1/2)^h by positivity]
  · linarith only [y,v,v₀,show (0:ℝ) ≤ (1/2)^h by positivity]

theorem wave_cost [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ)
    (p : 0 ≤ c) (g : c ≤ 1 → ‖signal N Y (radial N ρ i)‖ ≤ 1/40) :
    (if 2 < wave N m ρ Y i then wave N m ρ Y i else 0) ≤
      (signal m Y (radial N ρ i)*(jump m Y (radial N ρ i))^h).re+(2*h+2)*c+(1/2)^h := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  apply wave_step (jump_unit Y s.quiet.pos u) (e.trans s.quiet.acc) h (wave_bounds s Y i).1 p
  intro l
  have x := signal_trim Y (show m ≤ N by omega) a
  rw [show ‖z‖ = ρ from s.unit i] at x
  have y := norm_sub_norm_le (signal m Y z) (signal N Y z)
  rw [norm_sub_rev] at y
  have b : ‖signal N Y z‖ ≤ 1/40 := g l
  linarith only [x,y,s.quiet.trim,b]

end

/-! Linear mass bound on the directions of high density. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

def peaks (N m : ℕ) (ρ : ℝ) (Y : Rot E) :=
  (range N).filter (fun i => 2 < wave N m ρ Y i)

theorem WaveGrid.fees [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i ≤ (2*h+2)*c+N*(1/2)^h := by
  have a (i : ℕ) (hi : i ∈ range N) := wave_cost s Y i (g i hi).1 (g i hi).2
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel Y ρ s.quiet.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  simp only [radial] at y
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,j,zero_add] at y
  rw [peaks,sum_filter]
  exact y.trans (add_le_add_left (mul_le_mul_of_nonneg_left fee (by positivity)) _)

end

/-! Plancherel lower bound including the constant coefficient. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.energy (s : WaveGrid N m h k ρ) (Y : Rot E) :
    2*∑ i ∈ range N, wave N m ρ Y i ^ 2 =
      2*N+(N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2 := by
  have r := s.quiet.extra
  have a := real_sum Y ρ r
  rw [trim_energy Y (by omega : m ≤ N)] at a
  have b := s.total Y
  simp only [wave,radial,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have u (x : ℝ) : (1+x)^2 = 1+2*x+x^2 := by ring
  simp only [wave,radial,u,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [a,b]

theorem WaveGrid.large (s : WaveGrid N m h k ρ) (Y : Rot E)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (Y^i))^2) :
    (N:ℝ)*k ≤ 64*∑ i ∈ range N, wave N m ρ Y i ^ 2 := by
  have a (i : ℕ) (hi : i ∈ range k) :
      (1/2:ℝ)^2 * coeff Y i ^ 2 ≤ (ρ^(i+1)*coeff Y i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (s.mid.trans (pow_le_pow_of_le_one s.low s.high (mem_range.mp hi))) 2) (sq_nonneg _)
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono s.le) (fun _ _ _ => sq_nonneg _))
  rw [← mul_sum] at b
  have t : |tau (op (Y^0))| ≤ 1 := (tau_bound _).trans (norm_op _)
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,one_pow] at u
  have f := big.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ k)) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 8))
  rw [sum_range_succ'] at f
  change (k:ℝ) ≤ 8*((∑ i ∈ range k, coeff Y i ^ 2)+tau (op (Y^0))^2) at f
  have v : (k:ℝ) ≤ 32*(2+∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2) := by
    linarith only [f,b,u]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) N),s.energy Y]

end

/-! A band with concentrated powers must put mass at the peaks of the ambient wave. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem wave_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (s : WaveGrid N m h k ρ) (Y : Rot E) (V : Rot F)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (V^i))^2)
    (good : ∀ i ∈ range N, wave N m ρ Y i ≤ 2 → 128*wave N m ρ V i ≤ k) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ V i := by
  have a (i : ℕ) (hi : i ∈ range N) :
      128*wave N m ρ V i ^ 2 ≤ k*wave N m ρ V i+
        256*m*(if 2 < wave N m ρ Y i then wave N m ρ V i else 0) := by
    obtain ⟨p,q⟩ := wave_bounds s V i
    split
    · linarith only [mul_le_mul_of_nonneg_right q p,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p]
    · rename_i u
      linarith only [mul_le_mul_of_nonneg_right (good i hi (le_of_not_gt u)) p]
  have l := sum_le_sum a
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s.total V] at l
  rw [peaks,sum_filter]
  linarith only [l,s.large V big]

end

/-! Exact restriction to one invariant angle band. -/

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

omit [FiniteDimensional ℝ E] in
theorem shadow_zero {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) (v : P) :
    (Y^i) v = (↑((V^i) v) : E) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have a := x v
    rw [zero_mul] at a
    replace a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
    rw [pow_succ,pow_succ]
    change (Y^i) (Y (P.subtypeₗᵢ v)) = _
    rw [a]
    exact ih (V v)

theorem shadow_realTr {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) :
    realTr (P.starProjection*op (Y^i)) = realTr (op (V^i)) := by
  let L := P.orthogonalProjectionOnto.comp (op (Y^i))
  have w : L.comp P.subtypeL = op (V^i) := by
    ext v
    change (P.orthogonalProjectionOnto ((Y^i) v) : E) = (↑((V^i) v) : E)
    rw [shadow_zero x i]
    exact starProjection_eq_self_iff.mpr ((V^i) v).prop
  exact (realTr_rect P.subtypeL L).trans (congrArg realTr w)

theorem band_exact (p : 0 < dR E) (Y : Rot E) (b : Set ℝ) :
    ∃ V : Rot (bandSpace Y b), Shadows (bandSpace Y b).subtypeₗᵢ Y V 0 := by
  have a := band_comm p (X := Y) (Y := Y) (δ := 0) (by simp [commError]) b
  rw [mul_zero] at a
  simpa only [mul_zero] using band_correct a (by norm_num)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400


/-! Band dimension and the normalized trace of the exact restriction. -/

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

theorem size_band (Y : Rot E) (b : Set ℝ) :
    dR (bandSpace Y b) = ((bandSet (angleBand Y) b).card : ℝ) := by
  rw [dR,bandSpace,axis_rank]

theorem alive_band (v : b ∈ bandIds (angleBand Y)) : Nontrivial (bandSpace Y b) := by
  have s : 0 < (bandSet (angleBand Y) b).card := by
    obtain ⟨i,_,e⟩ := mem_image.mp v
    exact card_pos.mpr ⟨i,(band_point _ _ _).mpr e⟩
  have v : 0 < finrank ℝ (bandSpace Y b) := by rw [bandSpace,axis_rank]; exact s
  exact finrank_pos_iff.mp v

variable [Nontrivial E]

def bandSpin (Y : Rot E) (b : Set ℝ) : Rot (bandSpace Y b) :=
  Classical.choose (band_exact dR_pos Y b)

theorem band_moment (v : b ∈ bandIds (angleBand Y)) (n : ℕ) :
    realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      dR (bandSpace Y b) * tau (op ((bandSpin Y b)^n)) := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  rw [bandSpin,shadow_realTr (Classical.choose_spec (band_exact dR_pos Y b)),tau_eq,
    ← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! The diagonal entries of a band projection distinguish the band exactly. -/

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

theorem band_entry (Y : Rot E) (b : Set ℝ) (i : Fin (finrank ℝ E)) :
    cosWeight (angleBasis Y) (bandSpace Y b) i = if angleBand Y i = b then 1 else 0 := by
  unfold cosWeight bandSpace
  split
  · rename_i e
    subst b
    rw [starProjection_eq_self_iff.mpr (band_axis (angleBasis Y) (angleBand Y) i),
      real_inner_self_eq_norm_sq,(angleBasis Y).orthonormal.norm_eq_one,one_pow]
  · rename_i e
    rw [(starProjection_apply_eq_zero_iff _).mpr
      (band_orthogonal (angleBasis Y) (angleBand Y) e (band_axis _ _ i)),inner_zero_left]

theorem band_self_mass (Y : Rot E) (b : Set ℝ) :
    bandMass (angleBand Y) (cosWeight (angleBasis Y) (bandSpace Y b)) b =
      dR (bandSpace Y b) := by
  rw [size_band,bandMass]
  calc
    _ = ∑ _ ∈ bandSet (angleBand Y) b, (1:ℝ) := sum_congr rfl fun i hi => by
      rw [band_entry]
      simp only [(band_point _ _ _).mp hi,↓reduceIte]
    _ = _ := by simp

theorem band_trace_total (Y : Rot E) (n : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      realTr (op (Y^n)) := by
  have a := cos_weight_power (angle_diag Y) (⊤ : Submodule ℝ E) n
  rw [starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,one_mul] at a
  simp_rw [cos_weight_power (angle_diag Y),band_entry]
  rw [sum_comm,a]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  simp [band_mem,cosWeight,starProjection_top,(angleBasis Y).orthonormal.norm_eq_one]

end

/-! The rotation on each band has a large Fourier second moment. -/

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

variable [Nontrivial E]

theorem band_large (v : b ∈ bandIds (angleBand Y)) (p : 0 < k) (l : k ≤ finrank ℝ E) :
    (k:ℝ) ≤ 8*∑ n ∈ range k, tau (op ((bandSpin Y b)^n)) ^ 2 := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  have a : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u := band_square_trace (angle_diag Y) (bandSpace Y b) p (angle_band_near a l)
  have f := single_le_sum (f := fun c => bandMass (angleBand Y)
    (cosWeight (angleBasis Y) (bandSpace Y b)) c ^ 2) (fun _ _ => sq_nonneg _) v
  rw [band_self_mass] at f
  have z := (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k)).trans u
  simp_rw [band_moment v,mul_pow] at z
  rw [← mul_sum] at z
  apply le_of_mul_le_mul_left _ (pow_pos (dR_pos (E := bandSpace Y b)) 2)
  linarith only [z]

end

/-! The ambient wave is the dimension-weighted average of its band waves. -/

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

omit [FiniteDimensional ℝ E] in
theorem wave_sum (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    wave N m ρ Y i = 1+∑ n ∈ range m, tau (op (Y^(n+1)))*(radial N ρ i ^ (n+1)).re := by
  simp [wave,signal_form,Complex.re_sum,coeff]

variable [Nontrivial E]

theorem band_average (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i =
      dR E*wave N m ρ Y i := by
  have f : ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b) = dR E := by
    simp only [size_band,band_card_sum,Fintype.card_fin]
    rfl
  simp_rw [wave_sum,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,f,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  congr 1
  calc
    _ = ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^(n+1))) :=
      sum_congr rfl (fun _ v => (band_moment v _).symm)
    _ = _ := by rw [band_trace_total,tau_eq,← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! Estimate each heavy band by its mass in the peaks. -/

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

variable [Nontrivial E]

theorem band_nonnegative (s : WaveGrid N m h k ρ) (i : ℕ)
    (v : b ∈ bandIds (angleBand Y)) :
    0 ≤ dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  exact mul_nonneg dR_pos.le (wave_bounds s _ i).1

theorem band_focus (s : WaveGrid N m h k ρ) (l : k ≤ finrank ℝ E)
    (v : b ∈ bandIds (angleBand Y)) (p : 256*dR E ≤ k*dR (bandSpace Y b)) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  apply wave_focus s _ _ (band_large v s.pos l)
  intro i _ good
  have u := (single_le_sum (fun _ w => band_nonnegative s i w) v).trans_eq
    (band_average Y N m ρ i)
  apply le_of_mul_le_mul_left _ (dR_pos (E := bandSpace Y b))
  linarith only [u,mul_le_mul_of_nonneg_left good (dR_pos (E := E)).le,p]

end

/-! Sum the heavy band estimate without losing a factor for the number of bands. -/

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

variable [Nontrivial E] {r : ℕ}

theorem peak_mass (s : WaveGrid N m h k ρ) (Y : Rot E) (l : k ≤ finrank ℝ E)
    (p : 256*dR E ≤ (k:ℝ)*r) :
    (N:ℝ)*k*(bandLoss (angleBand Y) r).card ≤
      256*m*(dR E * ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i) := by
  have a (b : Set ℝ) (v : b ∈ bandIds (angleBand Y)) :
      (N:ℝ)*k*(if r < (bandSet (angleBand Y) b).card then
        ((bandSet (angleBand Y) b).card:ℝ) else 0) ≤
        256*m*∑ i ∈ peaks N m ρ Y, dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
    split
    · rename_i u
      have g : (r:ℝ) ≤ dR (bandSpace Y b) := by rw [size_band];exact_mod_cast u.le
      have o := band_focus s l v (p.trans (mul_le_mul_of_nonneg_left g (by positivity)))
      rw [← mul_sum,← size_band]
      have : Nontrivial (bandSpace Y b) := alive_band v
      linarith only [mul_le_mul_of_nonneg_right o (dR_pos (E := bandSpace Y b)).le]
    rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => band_nonnegative s i v)
  have u := sum_le_sum a
  rw [← mul_sum,← band_loss_sum,← mul_sum,sum_comm (s := bandIds (angleBand Y))] at u
  simp_rw [band_average] at u
  rwa [← mul_sum] at u

end

/-! Numerical cost of the exceptional set on the radial grid. -/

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

theorem wave_room (p : k ≤ t) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p)

theorem grid_fees (p : 20 ≤ t) (a : 0 ≤ c) (b : (t:ℝ)^20*c ≤ N) :
    (t:ℝ)^10*((2*(↑(t^2:ℕ):ℝ)+2)*c+N*(1/2)^(t^2)) ≤ N := by
  have q : (20:ℝ) ≤ t := by exact_mod_cast p
  have w : (1:ℝ) ≤ t := by linarith only [q]
  have u : (t:ℝ)^20 ≤ 2^(t^2) := by exact_mod_cast wave_room p
  have z : (t:ℝ)^20*(1/2)^(t^2) ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr u
  have e : 2*(t:ℝ)^10*(2*(t:ℝ)^2+2) ≤ (t:ℝ)^20 := by
    have f : 8*(t:ℝ)^12 ≤ (t:ℝ)^20 := by
      rw [show 20 = 8+12 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) q).trans
        (le_self_pow₀ w (by decide))) (by positivity)
    linarith only [f,pow_le_pow_right₀ w (by decide : 10 ≤ 12)]
  have i : 2*(t:ℝ)^10 ≤ (t:ℝ)^20 := by
    linarith only [e,pow_nonneg (by positivity : (0:ℝ) ≤ t) 12,
      pow_nonneg (by positivity : (0:ℝ) ≤ t) 10]
  have l := (mul_le_mul_of_nonneg_right i (show (0:ℝ) ≤ (1/2)^(t^2) by positivity)).trans z
  rw [Nat.cast_pow]
  linarith only [(mul_le_mul_of_nonneg_right e a).trans b,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) N)]

end

/-! A small total radial cost excludes a large union of heavy bands. -/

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

variable {indexDim : ℕ} [Θ : Zone indexDim]

theorem low_loss {x d : ℝ} (s : ProbeSpace t) (p : 0 < N) (q : 0 < k)
    (md : m = k*t^3) (dp : 0 ≤ d) (cp : 0 ≤ c)
    (a : (t:ℝ)^10*c ≤ N) (b : (N:ℝ)*k*x ≤ 256*m*(d*c)) :
    x ≤ 1/10^24*d := by
  have h : 256*(10:ℝ)^24 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 256*10^24 ≤ t)
  have l : 256*(10:ℝ)^24*(t:ℝ)^3 ≤ (t:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h]) (by decide)
  have z := (mul_le_mul_of_nonneg_right l cp).trans a
  rw [md,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N*(k:ℝ) by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (show 0 ≤ (k:ℝ)*d by positivity)]

theorem WaveGrid.light [Nontrivial E] {d : ℕ} (s : ProbeSpace t)
    (w : WaveGrid N m (t^2) (t^d) ρ) (md : m = t^d*t^3) (Y : Rot E)
    (l : t^d ≤ finrank ℝ E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c) (room : (t:ℝ)^20*c ≤ N)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    LightAt Y t d := by
  intro n _ hi
  have a : 256 ≤ t^(100*Θ.u) := (le_trans (by decide) s.large).trans (Nat.le_self_pow (by (have := Θ.shape; omega)) _)
  have b : 256*dR E ≤ (↑(t^d:ℕ):ℝ)*n := by
    unfold dR
    exact_mod_cast (Nat.mul_comm 256 _ ▸ (Nat.mul_le_mul_left (finrank ℝ E) a).trans hi :
      256*finrank ℝ E ≤ t^d*n)
  have cp : 0 ≤ c := (sum_nonneg (fun i h => (g i h).1)).trans fee
  have z := grid_fees (le_trans (by decide) s.large) cp room
  exact low_loss s w.size w.pos md dR_pos.le
    (sum_nonneg fun i _ => (wave_bounds w Y i).1)
    ((mul_le_mul_of_nonneg_left (w.fees Y A fee g) (by positivity)).trans z)
    (peak_mass w Y l b)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
    ∃ h : ℕ, h ≤ 500000 ∧ t^(97900*Θ.v+6) ≤ u^h ∧ 10*u^h+17 ≤ Pace.Sketch.momentOrder u d := by
  have b := a.big
  have v := a.huge
  have y := Nat.lt_pow_succ_log_self (by omega : 1 < u) (t^(97900*Θ.v+6))
  refine ⟨_,?_,y.le,?_⟩
  · have e : t^(97900*Θ.v+6) < u^500000 :=
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by (have := Θ.shape; omega) : (97900*Θ.v+6) < (97900*Θ.v+7))).trans_le
        (a.down (by (have := Θ.shape; omega)))
    have w := Nat.log_lt_of_lt_pow (show t^(97900*Θ.v+6) ≠ 0 by positivity) e
    omega
  have q : u^(Nat.log u (t^(97900*Θ.v+6))+1) ≤ t^(97900*Θ.v+6+Θ.v) := by
    rw [pow_succ]
    have f : u ≤ t^Θ.v := by simpa only [pow_one] using (a.up (by (have := Θ.shape; omega) : 7*Θ.v*1 ≤ 25*Θ.v))
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) f).trans_eq (pow_add _ _ _).symm
  have w : 0 < t^(97900*Θ.v+6+Θ.v) := by positivity
  have z := Nat.mul_le_mul_right (t^(97900*Θ.v+6+Θ.v)) (show 27 ≤ t by omega)
  rw [← pow_succ'] at z
  change 27*t^(97900*Θ.v+6+Θ.v) ≤ t^(97900*Θ.v+6+Θ.v+1) at z
  exact le_trans (by omega : 10*u^(Nat.log u (t^(97900*Θ.v+6))+1)+17 ≤ t^(97900*Θ.v+6+Θ.v+1))
    ((Nat.pow_le_pow_right (by omega) (by (have := Θ.shape; omega) : (97900*Θ.v+6+Θ.v+1) ≤ (98199*Θ.v))).trans a.order_low)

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
    μ.mean (scaledErrors u h 2 R M N) ≤ (power t (2*(59400*Θ.v)+1000*Θ.u))⁻¹ := by
  have f := a.big
  have q : power t (2*(59400*Θ.v)+1000*Θ.u) ≤ (power u 299998)^2 := by
    rw [sq,power_mul]
    exact Nat.cast_le.mpr (a.down (by (have := Θ.shape; omega)))
  have v : 0 < power t (2*(59400*Θ.v)+1000*Θ.u) := power_pos (by omega) _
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
theorem thin_price (g : ProbeSpace t) (b : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (f : finrank ℝ Q ≤ t^(indexDim-360*Θ.u)) : (t:ℝ)^27*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
  have l : 4 ≤ t := le_trans (by decide) g.large
  have d : 0 < dR E := by unfold dR;exact_mod_cast (show 0 < finrank ℝ E by omega)
  rw [← mul_assoc,← div_eq_mul_inv,div_le_one d]
  unfold dR
  exact_mod_cast calc
    t^27*(4*finrank ℝ Q) ≤ t^27*(t^1*t^(indexDim-360*Θ.u)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simpa using l) f)
    _ ≤ finrank ℝ E := by
      rw [← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by (have := Θ.shape; omega))).trans b.le

theorem long_light [Nontrivial E] (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u)
    (b : t^(indexDim-160*Θ.u) < finrank ℝ E) (f : finrank ℝ Q ≤ t^(indexDim-360*Θ.u))
    (z : Sketch.Shield Q (units4 J K) R (4*dR Q*(dR E)⁻¹))
    (s : ScalarList J K) (x : Commute J (op X)) (u₁ : Commute J (op U))
    (i : TwoTraces J X) (l : t^(97900*Θ.v+6) ≤ u^h)
    (w : scaledErrors u h 2 (screen R (units4 J K)) (op X) (adjoint (op X)) U ≤ 1) :
    LightAt ⁅X,U⁆ t (97900*Θ.v) := by
  have p := a.big
  obtain ⟨c,d⟩ := read_errors a.huge w
  have e : (power u 2)⁻¹ ≤ tol := by unfold tol;linarith only [a.tight]
  have sh := Θ.shape
  have wide := g.width
  exact arc_light g (by omega) ((Nat.pow_le_pow_right (by omega) (by (have := Θ.shape; omega))).trans b.le)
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
    (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (s : ScalarList J K) (x : Commute J (op X)) (b : TwoTraces J X) :
    ∃ F : Rot E → ℝ, (∀ U, 0 ≤ F U) ∧ (symLaw law).mean F ≤ (power t (2*(59400*Θ.v)+1000*Θ.u))⁻¹ ∧
      ∀ U, Commute J (op U) → F U ≤ 1 → LightAt ⁅X,U⁆ t (97900*Θ.v) := by
  obtain ⟨h,c,d,e⟩ := a.window
  obtain ⟨R,v⟩ := Sketch.shield Q (units4 J K)
  have z := m.long_rows a s (norm_op X) (show ‖adjoint (op X)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) v c e
  exact ⟨_,fun _ => scaledErrors_nonneg a.huge _ _,row_price a z,
    fun _ y w => long_light g a high m.rank v s x y b d w⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Conjugate the inverse word so the Gram entry represents the desired commutator. -/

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

open scoped commutatorElement

def commFrame (P : Submodule ℝ E) (X U : Rot E) :=
  frame (op ((U⁻¹*X*U)⁻¹)*P.starProjection)

theorem comm_dot [Nontrivial E] (P : Submodule ℝ E) (X U V : Rot E) :
    ⟪commFrame P X U,commFrame P X V⟫ =
      tau (P.starProjection*op ((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)) := by
  rw [commFrame,commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,
    ← mul_assoc,tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,
    mul_assoc,← map_mul]

theorem comm_one [Nontrivial E] (P : Submodule ℝ E) (X U : Rot E) :
    ⟪commFrame P X U,frame (op (1 : Rot E))⟫ =
      tau (P.starProjection*op (U⁻¹*X*U)) := by
  rw [commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,map_one,mul_one]

theorem comm_close [Nontrivial E] {U : Rot E}
    (h : commError P.starProjection U ≤ a) (X V : Rot E) :
    |tau (P.starProjection*op ⁅X,U*V⁻¹⁆)-⟪commFrame P X U,commFrame P X V⟫| ≤ a := by
  rw [comm_dot]
  have d : ⁅X,U*V⁻¹⁆ = U*((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)*U⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [d]
  exact projected_turn h _

end

/-! Taking expectations keeps the square of the projected trace. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open scoped commutatorElement

variable [Nontrivial E]

omit [DecidableEq (Rot E)] in
theorem comm_center (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    |tau (P.starProjection*op X)| ≤ ‖μ.mean (commFrame P X)‖+a := by
  have d := mean_atoms μ (fun _ => tau (P.starProjection*op X))
    (fun U => ⟪commFrame P X U,frame (op (1 : Rot E))⟫) (δ := a) (by
      intro i hi
      rw [comm_one]
      have v := projected_turn (h i hi) (i.2⁻¹*X*i.2)
      rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,
        mul_inv_cancel,mul_one] at v)
  erw [μ.mean_const,← μ.mean_inner (commFrame P X) (frame (op (1 : Rot E)))] at d
  have s := inner_estimate (μ.mean (commFrame P X)) (frame_unit (1 : Rot E)).le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp s).1],
    by linarith only [(abs_le.mp d).2,(abs_le.mp s).2]⟩

theorem comm_square (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    ‖μ.mean (commFrame P X)‖^2 ≤
      (symLaw μ).mean (fun U => tau (P.starProjection*op ⁅X,U⁆))+a := by
  rw [sym_eval,← real_inner_self_eq_norm_sq]
  have d := mean_atoms μ (fun V => μ.mean (fun U => tau (P.starProjection*op ⁅X,U*V⁻¹⁆)))
    (fun V => ⟪commFrame P X V,μ.mean (commFrame P X)⟫) (δ := a) (by
      intro j _
      erw [real_inner_comm (μ.mean (commFrame P X)) (commFrame P X j.2),
        μ.mean_inner (commFrame P X) (commFrame P X j.2)]
      exact mean_atoms _ _ _ (fun i hi => comm_close (h i hi) X _))
  erw [← μ.mean_inner (commFrame P X) (μ.mean (commFrame P X))] at d
  linarith only [(abs_le.mp d).1]

end

/-! The cost of exceptional atoms is below the squared projected trace. -/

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

theorem comm_gain (big : 120000000 ≤ t) (scope : ProbeSpace t) (lo : k ≤ (59400*Θ.v))
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) (r : a^2 ≤ b+(tower t 10000)⁻¹)
    (p : δ ≤ (power t (2*(59400*Θ.v)+1000*Θ.u))⁻¹) :
    invPower t (k+k+1000) ≤ b-δ := by
  have q : 6000001 ≤ t := by omega
  have sh := Θ.shape
  have u : (tower t 10000)⁻¹ ≤ invPower t (540000*Θ.v) :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big scope)
  have v := (seed_algebra big scope (by omega : k ≤ (250000*Θ.v)) h).trans r
  have j (i : ℕ) (d : k+k+1 < i) := invPower_gain q d (by norm_num : (3:ℝ) ≤ 6000001)
  change δ ≤ invPower t (2*(59400*Θ.v)+1000*Θ.u) at p
  linarith only [j (540000*Θ.v) (by omega),j (2*(59400*Θ.v)+1000*Θ.u) (by omega),j (k+k+1000) (by omega),p,u,v]

end

/-! A single atom attains the target trace and the required projection estimates. -/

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

theorem comm_atom [Nontrivial E] (big : 120000000 ≤ t) (scope : ProbeSpace t) (lo : k ≤ (59400*Θ.v))
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ (tower t 10000)⁻¹)
    (x : invPower t k ≤ |tau (P.starProjection*op X)|)
    {F : Rot E → ℝ} (p : ∀ U, 0 ≤ F U) (a : (symLaw μ).mean F ≤ (power t (2*(59400*Θ.v)+1000*Θ.u))⁻¹) :
    ∃ i ∈ (symLaw μ).atoms, F i.2 ≤ 1 ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op ⁅X,i.2⁆)| := by
  have v := comm_gain big scope lo (x.trans (comm_center h X)) (comm_square h X) a
  let f := fun U : Rot E => tau (P.starProjection*op ⁅X,U⁆)
  obtain ⟨i,u,b⟩ := max_mark (symLaw μ) (fun V => f V-F V)
  have d : (symLaw μ).mean (fun V => f V-F V) = (symLaw μ).mean f-(symLaw μ).mean F := by
    simp only [Law.mean,smul_sub,sum_sub_distrib]
  rw [d] at b
  have r := v.trans b
  have e : f i.2 ≤ 1 := (le_abs_self _).trans (by
    simpa only [strength,pow_one] using (strength_unit P ⁅X,i.2⁆ 1).2)
  have y := invPower_pos (by omega : 6000001 ≤ t) (k+k+1000)
  exact ⟨i,u,by linarith only [y,e,r],(r.trans (sub_le_self _ (p _))).trans (le_abs_self _)⟩

end

/-! The spectral spreading step on the surviving subspace. -/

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

theorem FieldDesign.spreads (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P) :
    SpreadStep (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  intro l h _ X x b k lo e
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  obtain ⟨i,r,j,f⟩ := comm_atom z.big g (lo.trans (by (have := Θ.shape; omega))) c e p y
  have t₁ := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn h x t₁,v i.2 (word_central z.left t₁) j,f⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Iteration entirely in the later interval. -/

section
open Sketch
variable {o : ℕ}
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

def LateBound (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q : ℕ) :=
  ∀ X ∈ normalRange D T q (heightN t 20000*n), LightAt X t (97900*Θ.v) →
    ¬ invPower t (59400*Θ.v+59400*Θ.v+1000) ≤ |tau (P.starProjection*op X)|

theorem late_bound [Nontrivial E]
    (a : Advances D T J P t n q (48950*Θ.v) (122540*Θ.v) (118800*Θ.v))
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (one : 1 ∈ D) (high : t^(indexDim-160*Θ.u) < finrank ℝ E) : LateBound D T P t n q := by
  have sh := Θ.shape
  intro X x l raw
  have first := a.2.1.output (m:=(118800*Θ.v)) (by decide) (by omega)
    x l (by omega : (59400*Θ.v+59400*Θ.v+1000) ≤ (250000*Θ.v)) raw (by omega) le_rfl (by omega)
  exact a.no_late h p s v big g base one high (by decide) (by omega) le_rfl first.2

end

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! Control the two parts of the complex trace by inserting a commuting rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

omit [DecidableEq (Rot E)] in
theorem rotation_of_unit (j : Imaginary J) : ∃ W : Rot E, op W = J := by
  have s (x : E) : J (J x) = -x := by
    change (J*J) x = -x
    rw [j.square]
    rfl
  have r (x : E) : ‖J x‖ ≤ ‖x‖ :=
    (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) j.norm)
  let g : E ≃ₗ[ℝ] E :=
    { toLinearMap := J.toLinearMap
      invFun := fun x => -J x
      left_inv := fun x => by change -J (J x) = x; rw [s,neg_neg]
      right_inv := fun x => by change J (-J x) = x; rw [map_neg,s,neg_neg] }
  let W : Rot E := { toLinearEquiv := g
                     norm_map' := fun x => le_antisymm (r x) (by
                       have u := r (J x)
                       rw [s,norm_neg] at u
                       exact u) }
  exact ⟨W,by ext x; rfl⟩

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem drop_phase {W : Rot E} (c : Commute (op W) (op Y)) :
    ⁅X*W,Y⁆ = ⁅X,Y⁆ := by
  have u : W*Y = Y*W := by
    ext x
    exact congrArg (fun M : E →L[ℝ] E => M x) c.eq
  rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,mul_assoc X W Y,u,
    ← mul_assoc X Y W,← mul_assoc (X*Y*W) W⁻¹ X⁻¹,mul_inv_cancel_right]

theorem FieldDesign.quiet_both [Nontrivial E]
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P)
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t 10000*n))
    (b : TwoTraces J X) :
    |tau (P.starProjection*op X)| ≤ invPower t (59400*Θ.v) ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t (59400*Θ.v) := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  have small (Z : Rot E) (phase : ∀ Y, Commute J (op Y) → ⁅Z,Y⁆ = ⁅X,Y⁆) :
      |tau (P.starProjection*op Z)| ≤ invPower t (59400*Θ.v) := by
    apply le_of_not_gt
    intro hi
    obtain ⟨i,r,j,f⟩ := comm_atom z.big g (by (have := Θ.shape; omega) : (59400*Θ.v) ≤ (59400*Θ.v)) c hi.le p y
    have t₁ := m.diffs o (relatives_inv s B) r
    have u := word_central z.left t₁
    rw [phase _ u] at f
    have h := range_comm z.big o (relatives_inv s B) pn (by decide : 3 ≤ 10000) x t₁
    have l := range_le o (Nat.mul_le_mul_right n
      (height_le z.big (by decide : 10000+1 ≤ 20000))) h
    exact gain _ l (v i.2 u j) f
  refine ⟨small X (fun _ _ => rfl),?_⟩
  rcases (scalar_cases z.units).1 with blank|j
  · rw [blank,zero_mul,zero_mul,map_zero,abs_zero]
    exact (invPower_pos (by have := z.big;omega) _).le
  obtain ⟨W,r⟩ := rotation_of_unit j
  have k := small (X*W) (fun _ y => drop_phase (by rw [r];exact y))
  rw [map_mul op] at k
  rw [mul_assoc,tau_comm J]
  rw [←mul_assoc,r] at k
  exact k

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! Test a projected mean against a rotation commuting with the conjugators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

variable {W : Rot E}

omit [DecidableEq (Rot E)] in
theorem mean_test [Nontrivial E] (h : A₁.Nonempty)
    (c : ∀ Y ∈ A₁, |tau (op W*op Y*P.starProjection)-b| ≤ ε) :
    |b| ≤ ‖frame (lead P A₁)‖+ε := by
  have l := expect_le (s:=A₁) h (fun U u => (abs_le.mp (c U u)).2)
  have r := le_expect (s:=A₁) h (fun U u => (abs_le.mp (c U u)).1)
  rw [expect_sub_distrib,expect_const h,mean_linear] at l r
  have j := inner_estimate (frame (lead P A₁)) (frame_unit W⁻¹).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_inv,lead,←mul_assoc] at j
  rw [lead]
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp j).1],by linarith only [r,(abs_le.mp j).2]⟩

theorem Shield.seed_test [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (lo : k ≤ (250000*Θ.v)) (h : invPower t k ≤ |tau (P.starProjection*op (W*X))|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 70000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big g lo (h.trans (mean_test (W:=W) ne ?_))
  intro Y y
  obtain ⟨U,p,rfl⟩ := mem_image.mp (r y)
  have e := pow_subset_pow_right one b (in_range.mp (u p)).1
  have uw : W*U = U*W := by
    ext x
    exact congrArg (fun M : E →L[ℝ] E => M x) (comm U p).eq
  rw [tau_comm _ P.starProjection,←map_mul op,←mul_assoc W,←mul_assoc W,uw,mul_assoc U W X]
  exact projected_turn (v.fix U e) (W*X)

theorem Platform.retain_test {W : Rot E} [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w)
    (x : X ∈ normalRange D T q (heightN t (5000*Θ.u)*n))
    (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (lo : k ≤ (250000*Θ.v)) (h : invPower t k ≤ |tau (P.starProjection*op (W*X))|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Retain A₁ X P t (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed_test big g one pair.small.sub sub ne comm lo h
  have l := (invPower_mono tp (by have := Θ.shape;omega : k+k+1 ≤ (510000*Θ.v))).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (Growth.Adaptive.schedule (by omega : 2 ≤ t) (rate.bound g)).2 rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp (rate.bound g) q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans sub,sep,unpack_size r ((a.trans b).trans y),odds_lower tp (rate.bound g) p f⟩

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! Pass a phase-sensitive trace through the middle count and the later power iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

theorem Platform.raise_test [Nontrivial E] {W : Rot E}
    (v : Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (g : ProbeSpace t) (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (lo : (57200*Θ.v) ≤ j) (hi : j ≤ (165000*Θ.v))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t 1000*n))
    (light : LightAt X t j) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (u : invPower t (max (88000*Θ.v) (j+(880*Θ.v))) ≤ |tau (P.starProjection*op (W*X))|) :
    Signal (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) 1002 (118800*Θ.v) (48950*Θ.v) := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  have a := v.1
  have f := a.span.trans (height_le z.big (by (have := Θ.shape; omega) : (220000*Θ.v-20000*Θ.u+4) ≤ (220000*Θ.v-8000*Θ.u)))
  have r := Nat.mul_le_mul_right n (height_le z.big (by (have := Θ.shape; omega) : 1000 ≤ (10000*Θ.u)))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  have sh := Θ.shape
  have funds : Funds j (Growth.Uniform.flex Θ.v j) := Or.inr ⟨lo,hi,le_rfl⟩
  have pay := m.count z g cp funds
  have fee := (Growth.Uniform.flex_bound sh.2.1 lo hi).2.2.1
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by (have := Θ.shape; omega) : 1000 ≤ (5000*Θ.u)))) x
  have t₀ := v.retain_test z.big g one sym funds.rate y comm
    (by omega : max (88000*Θ.v) (j+(880*Θ.v)) ≤ (250000*Θ.v))
    u sub sep p
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀.2 (118800*Θ.v-4) (by omega)
  have sig := v.repeat_signal m z h (z.late_repeat g _) (a.kept z.big one sym (by decide : 3 ≤ 1000) x q₁) q₂ q₃ q₄
    (by omega) (by decide) (by omega)
  rw [show (118800*Θ.v-4)+3+1=(118800*Θ.v) by omega] at sig
  exact sig

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! A projected trace bound at any admissible light scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

open Sketch.Spectrum

theorem Platform.fine_trace [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (cp : Growth.Uniform.AllGrids Θ.u Θ.v t) (lo : (57200*Θ.v) ≤ j) (hi : j ≤ (165000*Θ.v))
    (a : Advances (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (48950*Θ.v) (122540*Θ.v) (118800*Θ.v))
    (p₀ : SpreadStep (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t 1000*n))
    (light : LightAt X t j) :
    |tau (P.starProjection*op X)| ≤ invPower t (max (88000*Θ.v) (j+(880*Θ.v))) ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t (max (88000*Θ.v) (j+(880*Θ.v))) := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have small (W : Rot E) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y)) :
      |tau (P.starProjection*op (W*X))| ≤ invPower t (max (88000*Θ.v) (j+(880*Θ.v))) := by
    apply le_of_not_gt
    intro large
    have u := v.raise_test m z h g cp lo hi x light comm large.le
    exact a.no_late h p₀ z.units v.2.1 z.big g base one z.high (by decide) (by (have := Θ.shape; omega)) le_rfl u
  refine ⟨by simpa only [one_mul] using small 1 (fun Y _ => by rw [map_one];exact Commute.one_left _),?_⟩
  rcases (scalar_cases z.units).1 with blank|j
  · rw [blank,zero_mul,zero_mul,map_zero,abs_zero]
    exact (invPower_pos (by have := z.big;omega) _).le
  obtain ⟨W,w⟩ := rotation_of_unit j
  have k := small W (fun Y y => by rw [w];exact word_central z.left (in_range.mp (v.1.small.sub y)).1)
  have c := v.2.1.central m z (show LineScalar J K J from ⟨0,1,0,0,by simp⟩)
  rw [map_mul op,w,←mul_assoc,c] at k
  exact k

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! The later space supplies the real and complex conditions for all early relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

open Sketch.Spectrum

theorem band_peak : Funds (97900*Θ.v) (122540*Θ.v) := by
  have sh := Θ.shape
  right
  unfold Growth.Uniform.flex
  omega

theorem band_middle : Funds (74800*Θ.v) (91080*Θ.v) := by
  have sh := Θ.shape
  right
  unfold Growth.Uniform.flex
  omega

theorem Platform.all_steps {bits ord cap : ℕ}
    (v : Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (g : ProbeSpace t) (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (rep : CanRepeat J t bits ord (normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (2400*Θ.u)*n)))
    (fit : bits+cap+2 ≤ (220000*Θ.v-4*Θ.u)) (f : Funds (ord+ord) w) :
    Advances (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) ord w cap := by
  exact ⟨v.advance m z h rep fit g f.rate (m.count z g cp f),
    v.advance m z h rep fit g band_peak.rate (m.count z g cp band_peak),
    v.advance m z h rep fit g band_middle.rate (m.count z g cp band_middle)⟩

theorem Platform.scalar_range [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (sp : SpreadStep (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u)))) :
    HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) :=
  (m.square z g v.1.pos).high (m.budgeted z g cp v band_peak) v.2.1 sp
    (rel_one z.ne) z.big

theorem Shield.full_rank (v : Shield D t n q Q P) (big : 120000000 ≤ t) :
    finrank ℝ E ≤ 2*finrank ℝ P := by
  have w : 2 ≤ t^70000 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
  have o := (Nat.mul_le_mul_left (finrank ℝ Pᗮ) w).trans v.rk
  have u := P.finrank_add_finrank_orthogonal
  omega

theorem Shield.preserves (v : Shield (relatives s B) t n q Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η) :
    Commute P.starProjection J :=
  v.central m z (show LineScalar J K J from ⟨0,1,0,0,by simp⟩)

theorem Platform.secondary [Nontrivial E]
    (v : Platform (relatives s B) T t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t)
    (apart : heightN t (220000*Θ.v-25000*Θ.u)*n ≤ l)
    (fixed : Fixed ((relatives s B)^(heightN t (3000*Θ.u)*n*reachField η (tower t (220000*Θ.v-1360*Θ.u)))) id
        P.starProjection (tower t (220000*Θ.v-26000*Θ.u))⁻¹)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (gain : LateBound (relatives s B) T P t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (hi : HighLaw (relatives s B) T J t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (adv : Advances (relatives s B) T J P t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (48950*Θ.v) (122540*Θ.v) (118800*Θ.v))
    (p₀ : SpreadStep (relatives s B) T J P t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (2500*Θ.u)*n))
    {plan : FlexibleDigit.Plan t} (c₀ : FlexibleDigit.Bands plan)
    (ord : plan.orders=(165000*Θ.v)) (fee : plan.prec+1=(220000*Θ.v-26000*Θ.u))
    (ini : c₀.first=(57200*Θ.v)) (coarse : c₀.rough=(59400*Θ.v))
    (floor : c₀.floor=(88000*Θ.v)) (save : c₀.saving+2=(880*Θ.v)) :
    FlexibleDigit.Control c₀ P J X := by
  have sh := Θ.shape
  have wide := g.2.2.trans (Nat.log_le_self _ _)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have pl : n ≤ l := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) apart
  have tp : 0 < t := by omega
  have e (i : ℕ) (h : i ≤ t^(3*(165000*Θ.v)+1)) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (3000*Θ.u)*n) := by
    have h₂ : (3*(165000*Θ.v)+1) ≤ t^2 := le_trans (by omega : (3*(165000*Θ.v)+1) ≤ t)
      (Nat.le_self_pow (by decide) _)
    exact range_le o (move_index b (by (have := Θ.shape; omega) : 3 ≤ (2500*Θ.u))
      (by (have := Θ.shape; omega) : (2500*Θ.u) < (3000*Θ.u)) h h₂ n) (range_pow o x i)
  have f (i : ℕ) (h : i ≤ t^(165000*Θ.v)) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (3000*Θ.u)*l) :=
    range_le o (Nat.mul_le_mul_left _ pl) (e i (h.trans (Nat.pow_le_pow_right tp (by (have := Θ.shape; omega)))))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [FlexibleDigit.Plan.error,fee]
    have g₀ := range_le o (Nat.mul_le_mul_right n (height_le b (by (have := Θ.shape; omega) : (2500*Θ.u) ≤ (3000*Θ.u)))) x
    exact fixed X (in_range.mp g₀).1
  · rw [ord]
    exact fun i h z₀ => (high _ (e i h) z₀).trans (by norm_num)
  · rw [ord,FlexibleDigit.Plan.error,fee]
    intro i h y
    have u := high _ (e i (h.trans (Nat.pow_le_pow_right tp (by (have := Θ.shape; omega))))) y
    have gap : ‖frame (deviation J (X^i))‖ ≤ 1/10^12 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [deviation_square z.units]
      nlinarith only [u,sq_nonneg (bias J (X^i)-1)]
    obtain ⟨N,a,c,_,d⟩ := v.2.1.approx m z (f i h) (v.mid b (by (have := Θ.shape; omega))) v.1.pos
      (v.mid b (by (have := Θ.shape; omega))) (LineScalar.of_complex _ _ _) gap
    have hp := v.2.1.full_rank b
    have ep : 0 < finrank ℝ E := finrank_pos
    exact scalar_phase z.units (by omega) a c (word_central z.left (in_range.mp (f i h)).1)
      (v.2.1.preserves m z) d (inv_const b (by (have := Θ.shape; omega)) (by (have := Θ.shape; omega)) (by norm_num))
  · rw [ord,coarse]
    intro i h a c
    have w : heightN t (3000*Θ.u)*n ≤ heightN t 10000*l :=
      (Nat.mul_le_mul_right n (height_le b (by (have := Θ.shape; omega) : (3000*Θ.u) ≤ (220000*Θ.v-25000*Θ.u)))).trans
        (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
    have y := range_le o w (e i (h.trans (Nat.pow_le_pow_right tp (by (have := Θ.shape; omega)))))
    have co : TwoTraces J (X^i) := by
      refine ⟨a.trans (by norm_num),?_⟩
      rw [bias,map_pow] at c
      exact c.trans (by norm_num)
    have u := m.quiet_both z g v.1.pos v.2.1 gain y co
    exact max_le u.1 u.2
  rw [ini,ord,floor,save]
  intro i h j lo cap energy
  have w : heightN t (3000*Θ.u)*n ≤ heightN t 1000*l :=
    (Nat.mul_le_mul_right n (height_le b (by (have := Θ.shape; omega) : (3000*Θ.u) ≤ (220000*Θ.v-25000*Θ.u)))).trans
      (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
  have sum : (∑ k ∈ range (t^j), strength P X (i*(k+1))^2) ≤ (t:ℝ)^8505 := by
    refine le_trans (sum_le_sum ?_) (energy.trans (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1:ℝ) ≤ t) (by decide)))
    intro k _
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have light := shifted_light b g v.2.1.trace z.high (by omega : j ≤ (indexDim-160*Θ.u)) sum
  have y := range_le o w (e i (h.trans (Nat.pow_le_pow_right tp (by (have := Θ.shape; omega)))))
  have u := v.fine_trace m z g base hi cp lo cap adv p₀ y light
  exact max_le u.1 u.2

theorem FieldDesign.renewal
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t) (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2))
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u)))) :
    CanRepeat J t 270108 (82500*Θ.v) (normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (2400*Θ.u)*n)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  obtain ⟨l,P,μ,A,C,hl,v,f⟩ := m.second_platform z g pn sn
  have h := v.2.1.preserves m z
  have pr : Plane.Preserves P J := fun x => congrArg (fun M : E →L[ℝ] E => M x) h.eq
  have sym := relatives_inv s B
  have sh := Θ.shape
  have wide := g.2.2.trans (Nat.log_le_self _ _)
  have spread := m.spreads z g v.1.pos v.2.1
  have hi := v.scalar_range m z g cp spread
  have feet : Funds ((48950*Θ.v)+(48950*Θ.v)) (122540*Θ.v) := by
    rw [show (48950*Θ.v)+(48950*Θ.v)=(97900*Θ.v) by omega]
    exact band_peak
  have adv := v.all_steps m z hi g cp (z.late_repeat g _)
    (cap:=(118800*Θ.v)) (by omega) feet
  have gain := late_bound adv hi spread z.units v.2.1 a g base o z.high
  obtain ⟨plan,L,R,H,F⟩ := FlexibleDigit.induction_ready sh.2.1 sh.1
    (by omega : 2*(660000*Θ.v)+22 ≤ t)
  obtain ⟨bands,ini,coarse,floor,save⟩ :=
    FlexibleDigit.bands_exist (by omega) R (by rw [R];exact base)
  intro S sub safe thin large
  rw [show (82500*Θ.v)+(82500*Θ.v)=plan.orders by omega]
  refine FlexibleDigit.avoids bands z.units pr S id ?_ thin ?_ v.2.1.rk
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans_lt z.high)
    (z.dim.trans (Nat.pow_le_pow_right (by omega) (by omega))) large
  · intro X x Y y
    exact (safe _ x _ y).central
  intro X x Y y _
  exact v.secondary m z g hl f high gain base hi cp adv spread
    (range_pair a o (relatives_inv s B)
      (by omega : 3 ≤ (2400*Θ.u)) (by omega : (2400*Θ.u) < (2500*Θ.u)) (sub x) (sub y))
    bands R F ini coarse floor save

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! The initial choice and all subsequent choices in the same configuration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

theorem FieldData.eliminate [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : Growth.VariableOrder.threshold (165000*Θ.v) ≤ t)
    (cp : Growth.Uniform.AllGrids Θ.u Θ.v t) : False := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have sh := Θ.shape
  obtain ⟨T,Q,law,m⟩ := z.design
  obtain ⟨n,P,μ,A,C,sn,v⟩ := m.platform z g
  have o : 1 ∈ relatives s B := rel_one z.ne
  have spread := m.spreads z g v.1.pos v.2.1
  have hi := v.scalar_range m z g cp spread
  have rep := m.renewal z g base cp v.1.pos sn hi
  have p₀ : Funds ((82500*Θ.v)+(82500*Θ.v)) (Growth.Uniform.fast Θ.u Θ.v) :=
    Or.inl ⟨by omega,rfl⟩
  have a := v.all_steps m z hi g cp rep (cap:=(220000*Θ.v-105600*Θ.u)) (by omega) p₀
  exact a.no_first hi spread z.units v.2.1 z.big g base o z.high (v.signal m z hi g)

end Moving
end Front
end BGT.Gap.Power.Rotations
end

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Front.Moving

theorem selected_fields_hold : SelectedFields := by
  intro u v _
  obtain ⟨L,t0⟩ := probe_cutoff v
  refine ⟨max L (Growth.VariableOrder.threshold (165000*v)),?_⟩
  intro t ht grids d Z hu hv caseF
  let _ : Zone d := Z
  obtain ⟨p,I,_,E,_,_,_,_,s,B,J,K,η,data⟩ := caseF
  exact data.eliminate (t0 t (le_trans (le_max_left _ _) ht) d Z hv)
    (by rw [hv];exact le_trans (le_max_right _ _) ht) (by rw [hu,hv];exact grids)

theorem single_holds : Single := one_field selected_fields_hold

end Growth.Uniform
end
