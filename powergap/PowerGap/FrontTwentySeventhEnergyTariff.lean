/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhEnergyBucket
public import PowerGap.MeanVariance
public import PowerGap.AscentCost

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Keeping a large fibre at a controlled cost in the projected energy. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_large (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E)
    (ne : (bucket A₁ g₁ Z).Nonempty) :
    (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤ 10 := by
  have w : (1+level P A₁)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [level_nn P A₁])
      (show 1+level P A₁ ≤ 2 by linarith only [level_le P h]) 2).trans
    norm_num
  have r := level_le P (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((forecast_bucket (P:=P) far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left r (sq_nonneg (1+level P A₁)),e])

theorem forecast_gain {G W : ℕ} (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε)
    (start : 10*ε ≤ level P A₁)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ)
    (into : ∀ x ∈ A₁ ×ˢ A₁, g₁ x ∈ A₂)
    (pos : 0 < W) (budget : A₂.card^2 ≤ G*(A₁ ×ˢ A₁).card) (pay : 10*G/W ≤ 10*ε)
    (mix : 2*level P A₁*(1+level P A₁)-ε ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ W*C.card ∧
      2*level P A₁*(1+level P A₁)-19*ε < (1+level P A₁)^2*level P C := by
  let y := 2*level P A₁*(1+level P A₁)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (level P A₁)]
  have m : y+10*G/W < 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x := by
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into pos budget yp
    (fun Z _ => forecast_large h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := forecast_bucket (P:=P) far fine p cl Z
  refine ⟨(bucket A₁ g₁ Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end

/-! Rounding a pair at the expanded net using the ordinary word bound. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

omit [FiniteDimensional ℝ E]

theorem within_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (u : R₀ ∈ D^(heightN t 230000*n*q))
    (x : X ∈ normalRange D T q (heightN t 215000*n))
    (y : Y ∈ normalRange D T q (heightN t 215000*n)) :
    X*R₀*Y⁻¹*R₀⁻¹ ∈ normalRange D T q (expandAt t*n) := by
  have v := range_mul one x (range_act one sym (range_inv sym y) u)
  rw [mul_assoc X R₀, mul_assoc X]
  have b := Nat.mul_le_mul_right n (height_le big (by decide : 215000 ≤ 230000))
  have c := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 230000))
    (by decide) (by decide : 230000 < 240000) (by decide : 4 ≤ 80000))
  rw [mul_assoc] at c
  exact range_le one (by unfold expandAt;omega) v

theorem round_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n))
    (u : R₀ ∈ D^(heightN t 230000*n*q)) :
    ∃ f : Rot E × Rot E → Rot E, (∀ x ∈ A₁ ×ˢ A₁, f x ∈ A₂) ∧
      ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (f x*R₀)‖ ≤ 2*gridTheta t := by
  have h (x : Rot E × Rot E) (v : x ∈ A₁ ×ˢ A₁) :=
    net.cover _ (within_window big one sym u (w (mem_product.mp v).1) (w (mem_product.mp v).2))
  choose! f m d using h
  refine ⟨f,m,fun x hx => ?_⟩
  have b := d x hx
  rw [← ud.right R₀,mul_assoc _ R₀⁻¹,inv_mul_cancel,mul_one] at b
  exact b

end

/-! The additive precision and the price of discarded fibres. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem energy_precision (big : 120000000 ≤ t) :
    (tower t 4)⁻¹ ≤ invPower t 100000000 := by
  have dim : t ≤ t^71300000 := Nat.le_self_pow (by decide) _
  have q : power t 100000000 ≤ tower t 4 := by
    simpa only [power,one_mul,Nat.cast_pow] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 100000000+1 ≤ t)
  exact inv_anti₀ (power_pos (by omega) _) q

theorem energy_pay (big : 120000000 ≤ t) (k : ℕ)
    (le : invPower t 100000000 ≤ ε) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*ε := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div,mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (energy_precision big).trans le

theorem energy_noise (big : 120000000 ≤ t) :
    32*(tower t 20000)⁻¹ ≤ invPower t 100000000 ∧
    2*gridTheta t ≤ invPower t 100000000 := by
  have p := tower_big (by omega : 6000001 ≤ t) 4 (by decide)
  exact ⟨(inv_fee big (by decide : 4 < 20000) (by linarith only [p])).trans (energy_precision big),
    (inv_fee big (by decide : 4 < 26222937) (by linarith only [p])).trans (energy_precision big)⟩

end

/-! A scale proportional to the current score covers all error terms. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def scoreFee (t : ℕ) (a : ℝ) := a*invPower t 20000

theorem score_values (big : 120000000 ≤ t) (low : invPower t 90000000 ≤ a)
    (hi : a ≤ 1) :
    0 < scoreFee t a ∧ scoreFee t a ≤ 1 ∧ 10*scoreFee t a ≤ a ∧
    invPower t 100000000 ≤ scoreFee t a ∧ 2*gridTheta t ≤ scoreFee t a ∧
    16*(invPower t 70000*a+(tower t 20000)⁻¹) ≤ scoreFee t a ∧
    320000*scoreFee t a ≤ a*invPower t 1000 := by
  have h : 6000001 ≤ t := by omega
  have ap := (invPower_pos h _).trans_le low
  have p := invPower_pos h 20000
  have l : invPower t 100000000 ≤ a*invPower t 20000 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low p.le)
    rw [invPower_mul];exact invPower_mono h (by decide)
  have m : 10*(a*invPower t 20000) ≤ a := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right ap.le
      (by linarith only [invPower_tiny h (by decide : 1 ≤ 20000)])
  obtain ⟨c,d⟩ := energy_noise big
  unfold scoreFee
  refine ⟨mul_pos ap p,by linarith only [m,hi],m,l,d.trans l,?_,?_⟩
  · have e := invPower_gain h (by decide : 20000 < 70000)
      (by norm_num : (32:ℝ) ≤ 6000001)
    linarith only [mul_le_mul_of_nonneg_left e ap.le,c.trans l]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (invPower_gain h (by decide) (by norm_num)) ap.le

end

/-! The one-step increase in odds using the two nets and the common projection. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem ascend_projected (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n)) (ne : A₁.Nonempty)
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁)
    (gap : invPower t 1000 < 1-level P A₁) (odds : b*(1-level P A₁) ≤ level P A₁) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ 2^(2*k+t^4)*C.card ∧
      level P A₁ ≤ level P C ∧ (15999/8000)*b*(1-level P C) ≤ level P C := by
  obtain ⟨ep,le,st,d,f,loss,h⟩ := score_values big low (level_le P ne)
  have z := grid_fit big g
  have r : 2*(2*gridTheta t) ≤ 1/10^11 := by linarith only [z.1]
  have pp : 0 ≤ (tower t 20000)⁻¹ := (inv_pos.mpr (tower_pos _ _)).le
  simp only [invPower,power,Nat.cast_pow] at loss
  obtain ⟨U,u,l⟩ := middle_choice big one sym law c ne pp (by positivity) loss
  obtain ⟨a,into,cl⟩ := round_window big one sym net w u
  have j : A₂.card^2 ≤ 2^(2*k)*(A₁ ×ˢ A₁).card := by
    rw [card_product,two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq A₂.card).le.trans (Nat.mul_le_mul cost cost)
  obtain ⟨C,v,s,p,y⟩ := forecast_gain ne far r f le ep st cl into
    (by positivity) j (energy_pay big k d) l
  exact ⟨C,v,s,p,score_odds (level_nn _ _) gap (level_le _ s) ep.le le_rfl
    (invPower_pos (by omega) _).le h y odds⟩

end

/-! Uniformly separated sets with at least three words retain variance. -/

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

theorem level_mean (P : Submodule ℝ E) (A₁ : Finset (Rot E)) : level P A₁ ≤ meanScore A₁ := by
  rw [level,meanScore,lead,frame,frame,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (vec_right_contraction _ P.starProjection_norm_le) (norm_nonneg _)) _

theorem level_gap [Nontrivial E] (big : 120000000 ≤ t)
    (sz : 3 ≤ A₁.card) (far : HSSeparated A₁ (1/10^11)) (P : Submodule ℝ E) :
    invPower t 1000 < 1-level P A₁ := by
  by_contra! u
  have h : (10000000:ℝ) ≤ t := by exact_mod_cast (by omega : 10000000 ≤ t)
  have d : (10:ℝ)^28 ≤ power t 1000 := by
    refine le_trans ?_ (power_mono (by omega) (by decide : 4 ≤ 1000))
    rw [power,Nat.cast_pow]
    exact le_trans (by norm_num : (10:ℝ)^28 ≤ 10000000^4)
      (pow_le_pow_left₀ (by norm_num) h _)
  have b := inv_anti₀ (by norm_num : (0:ℝ) < 10^28) d
  have z : 1-meanScore A₁ ≤ (1/10^11)^2/32 := by
    change invPower t 1000 ≤ _ at b
    linarith only [level_mean P A₁,b,u]
  obtain ⟨C,w,s,k⟩ := half_diameter (card_pos.mp (by omega)) (by norm_num) z
  have e : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro X x Y y
    by_contra ne
    exact (far X (w x) Y (w y) ne).not_ge ((k X x Y y).trans (by norm_num))
  omega

end

/-! The number of words survives every intermediate doubling of the loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem charge_bound (p : m ≤ j) :
    charges t k m ≤ 2^j*(k+t^4) := by
  have s := charges_id t k m
  exact (Nat.le.intro s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p))

theorem charge_three (room : 2^j*(k+t^4)+2 ≤ H) (p : m ≤ j)
    (size : 2^H ≤ n) (cost : n ≤ 2^charges t k m*l) :
    3 ≤ l := by
  have b := charge_bound (k:=k) (t:=t) p
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k m+2 ≤ H by omega)).trans (size.trans cost)
  rw [pow_add] at a
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.le_of_mul_le_mul_left a (by positivity))

end

/-! Ascent of the projected score through a prescribed number of rounds. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem projected_rounds [Nontrivial E] (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n))
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁) (a₀ : 0 ≤ b) (start : b ≤ level P A₁)
    (room : 2^j*(k+t^4)+2 ≤ H) (size : 2^H ≤ A₂.card) (p : l ≤ j) :
    ∃ C ⊆ A₁, 3 ≤ C.card ∧ A₂.card ≤ 2^charges t k l*C.card ∧
      level P A₁ ≤ level P C ∧ ((15999/8000)^l*b)*(1-level P C) ≤ level P C := by
  induction l with
  | zero =>
    refine ⟨A₁,Subset.rfl,charge_three room p size cost,cost,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right a₀ (sub_le_self _ (level_nn _ _))).trans start
  | succ i ih =>
    obtain ⟨C,u,sz,k₁,l₁,y⟩ := ih (by omega)
    have sep : HSSeparated C (1/10^11) := fun _ x _ z => far _ (u x) _ (u z)
    obtain ⟨F,f,_,k₂,l₂,o⟩ := ascend_projected big g one sym net law c (u.trans w)
      (card_pos.mp (by omega)) sep k₁ (low.trans l₁) (level_gap big sz sep P) y
    rw [← charges] at k₂
    refine ⟨F,f.trans u,charge_three room p size k₂,k₂,l₁.trans l₂,?_⟩
    rw [pow_succ',mul_assoc _ _ b]
    exact o

end

/-! Charging relative to the actual size of the net. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def netPay (t H d k : ℕ) := H/testCount t+1+d*t^k

theorem net_recoup (big : 120000000 ≤ t)
    (slow : testCount t*Nat.log 2 x ≤ (testCount t+1)*Nat.log 2 y)
    (ne : y ≠ 0) (pr : y ≤ z*2^(d*t^k)) : x ≤ 2^netPay t (Nat.log 2 y) d k*z := by
  have tp : 0 < testCount t := by unfold testCount; positivity
  have b := Nat.mod_add_div (Nat.log 2 y) (testCount t)
  have f := Nat.mod_lt (Nat.log 2 y) tp
  have r : Nat.log 2 x ≤ Nat.log 2 y+Nat.log 2 y/testCount t := by
    by_contra! e
    have h := Nat.mul_le_mul_left (testCount t) (Nat.succ_le_of_lt e)
    rw [add_mul,one_mul] at slow
    rw [Nat.succ_eq_add_one,mul_add,mul_one,mul_add] at h
    omega
  have g : x ≤ 2^(Nat.log 2 x+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  refine g.trans ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right r 1)).trans ?_)
  rw [netPay,add_assoc (Nat.log 2 y),pow_add,pow_add _ _ (d*t^k)]
  have a := Nat.pow_log_le_self 2 ne
  exact (Nat.mul_le_mul_right _ (a.trans pr)).trans_eq (by ring)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
