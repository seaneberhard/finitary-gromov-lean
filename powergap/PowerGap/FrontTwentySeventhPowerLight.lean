/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSelectEnd
public import PowerGap.PowerQuiet

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
  have a : (16:ℝ)*10^24*(t:ℝ)^8750 ≤ (t:ℝ)^10000 := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^8750)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by decide)
  have b : dR E*(t:ℝ)^10000 ≤ (l:ℝ)*n := by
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
def orderTime (t o : ℕ) := orderCap t o ^ 757662

theorem order_small (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) : orderCap t o ≤ (t^27)^757661 := by
  rw [orderCap,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem order_bound (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) {i r : ℕ} (lo : 3 ≤ j) (v : j < k)
    (u : r ≤ orderTime t o) (h : i ≤ orderCap t o*orderCap t o) (n : ℕ) :
    r*i*(heightN t j*n) ≤ heightN t k*n := by
  have e := Nat.mul_le_mul u h
  rw [orderTime,orderCap,← pow_mul,← pow_add,← pow_add] at e
  exact move_index big lo v e (le_trans
    (by omega : (o+o)*757662+((o+o)+(o+o)) ≤ 120000000^2)
    (Nat.pow_le_pow_left big 2)) n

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
theorem power_progression (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) (h : k ≤ orderCap t o*orderCap t o) :
    X^(r*k) ∈ normalRange D T q (heightN t (j+1)*n) :=
  range_le one (order_bound big valid lo (by omega) u h n) (range_pow one x _)

omit [FiniteDimensional ℝ E] in
theorem power_inside (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (lo : 3 ≤ j) (u : r ≤ orderTime t o) :
    X^r ∈ normalRange D T q (heightN t (j+1)*n) := by
  have p : 0 < orderCap t o := pow_pos (by omega : 0 < t) _
  simpa only [mul_one] using power_progression big valid one x lo u
    (show 1 ≤ orderCap t o*orderCap t o from Nat.mul_pos p p)

theorem HighLaw.step [Nontrivial E] (h : HighLaw D T J t n q) (s : ScalarList J K)
    (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) (one : 1 ∈ D)
    (x : X ∈ normalRange D T q (heightN t l*n)) (lo : 3 ≤ l) (hi : l ≤ 140000)
    (u : r ≤ orderTime t o) :
    ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (r*i) → returns J X (r*j) → returns J X (r*(i-j)) := by
  intro i e j f a b
  have w (k : ℕ) (d : k ≤ orderCap t o*orderCap t o) (hit : returns J X (r*k)) :
      1-bias J (X^(r*k)) ≤ (1/100)^2 :=
    (h _ (range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l+1 ≤ 150000)))
      (power_progression big valid one x lo u d)) hit).trans (by norm_num)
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
  0 < k ∧ k ≤ orderTime t o ∧ f 1 ≤ f k ∧ ((↑(t^27:ℕ):ℝ))^3 ≤ f k ∧
    ∀ j < orderCap t o, f (k*(j+1)) ≤ (↑(t^27:ℕ):ℝ)*f k

omit [FiniteDimensional ℝ E] in
theorem power_base (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500) (d : divisorBase ≤ t) :
    6000001 ≤ t^27 ∧ divisorBase ≤ t^27 ∧ 0 < orderCap t o ∧ orderCap t o ≤ (t^27)^757662 :=
  ⟨(le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)),
    d.trans (Nat.le_self_pow (by decide) _),pow_pos (by omega : 0 < t) _,
    (order_small big valid).trans (Nat.pow_le_pow_right (by positivity : 0 < t^27) (by decide))⟩

theorem power_choice [Nontrivial E] (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500)
    (base : divisorBase ≤ t) (clear : ¬ Resonance J (t^(o+o)) X)
    (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (1*i) → returns J X (1*j) → returns J X (1*(i-j))) (P : Submodule ℝ E) :
    (∑ j ∈ range (orderCap t o), strength P X (1*(j+1))^2 ≤ (t:ℝ)^8505) ∨
      ∃ k, GoodPower J P X t k o := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  by_cases g : ∃ j, 0 < j ∧ j ≤ orderCap t o ∧
      (↑(t^27:ℕ):ℝ)^3 ≤ quality (returns J X) (strength P X) (orderCap t o) j
  · exact Or.inr (loud_quality b p (order_small big valid) (strength_unit P X) g)
  push Not at g
  have l := quiet_powers (A:=returns J X) (W:=strength P X) b d p m le_rfl
    (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩) s (fun j a c => (g j a c).le)
  rw [Nat.cast_pow,← pow_mul] at l
  exact Or.inl l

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
  have w : (3:ℝ) ≤ (↑(t^27:ℕ):ℝ)^3 := by
    exact_mod_cast (show 3 ≤ (t^27)^3 from
      le_trans (by omega : 3 ≤ t) ((Nat.le_self_pow (by decide) t).trans
        (Nat.le_self_pow (by decide) _)))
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

theorem GoodPower.sum (h : GoodPower J P X t k o) (big : 120000000 ≤ t) (valid : 4000000 ≤ o ∧ o ≤ 10138500)
    (base : divisorBase ≤ t) (s : ∀ i ≤ orderCap t o*orderCap t o, ∀ j < i,
      returns J X (k*i) → returns J X (k*j) → returns J X (k*(i-j)))
    (sm : strength P X k ≤ invPower t 4000000) :
    ∑ j ∈ range (t^8000000), strength P X (k*(j+1))^2 ≤ (t:ℝ)^8505 := by
  obtain ⟨b,d,p,m⟩ := power_base big valid base
  obtain ⟨_,_,_,_,g⟩ := h
  have l : t^8000000 ≤ orderCap t o := Nat.pow_le_pow_right (by omega : 0 < t) (by omega)
  have u := stable_powers b d p m l s g
  have v : (↑(t^8000000:ℕ):ℝ)*(strength P X k)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) sm 2)
      (Nat.cast_nonneg _)).trans ?_
    rw [sq,invPower_mul,invPower,power,show 4000000+4000000=8000000 by decide,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < t) _).ne')]
  rw [mul_left_comm,Nat.cast_pow t 27,← pow_mul] at u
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
    (high : t^70479000 < finrank ℝ E) (m : j ≤ 70479000)
    (a : ∑ i ∈ range (t^j), strength P X (k*(i+1))^2 ≤ (t:ℝ)^8505) :
    LightAt (X^k) t j :=
  light_six s (pow_pos (by omega : 0 < t) _)
    ((Nat.pow_le_pow_right (by omega) m).trans high.le) le_rfl
    (light_complement s g) (shifted_total big a)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
