/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFourthOrders
public import PowerGap.FrontThirtyFourthScores

/-! FrontThirtyFourthTailClique -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Ordinary return detection on the later averaging interval. -/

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

open Sketch.Spectrum

def lateCost (d t i : ℕ) :=
  t^(i+1)*(t^(i+1)*(2^(d*t^13314456)*2^84+1)^(t^(i+1)))

theorem late_clique [Nontrivial E] (big : 120000000 ≤ t) (ne : G₀.Nonempty)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : invPower t i₀ ≤ level P G₀)
    (l : lateCost (finrank ℝ E) t i₀ ≤ G₀.card) :
    ∃ F ⊆ G₀, 2^(finrank ℝ E*t^13314456)*2^84 < F.card ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y →
        invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  have p : 0 < tau P.starProjection := lt_of_lt_of_le (by norm_num) (projected_mass big r)
  have up := (le_abs_self _).trans ((tau_bound _).trans P.starProjection_norm_le)
  have v : 6000001 ≤ t := by omega
  have a := invPower_gain v (by omega : i₀ < i₀+1) (by norm_num : (9:ℝ) ≤ 6000001)
  have e : 8*(((t^(i₀+1):ℕ):ℝ))⁻¹ < ‖scaledPoint P (lead P G₀)‖^2 := by
    rw [scaled_square]
    change 8*invPower t (i₀+1) < _
    have c : level P G₀ ≤ (tau P.starProjection)⁻¹*level P G₀ :=
      le_mul_of_one_le_left (level_nn _ _) (one_le_inv₀ p |>.mpr up)
    linarith only [c,h,a,invPower_pos v (i₀+1)]
  obtain ⟨F,o,m,b⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun X _ => scaled_unit p X) (scaled_mean P G₀) e l
  refine ⟨F,o,m,?_⟩
  intro X x Y y n
  have s := b _ x _ y n
  rw [scaled_square,scaled_pair,mul_div_assoc] at s
  have d := lt_of_mul_lt_mul_left s (inv_pos.mpr p).le
  exact le_trans (by linarith only [a,d,h,invPower_pos v (i₀+1)]) (le_abs_self _)

theorem FamilyRules.short_tail (h : FamilyRules J t A₁) (big : 120000000 ≤ t) :
    ReturnFamily J (heightN t 25488000) (t^13311000) (invPower t 32400) A₁ id := by
  intro X x Y y
  have a := h.safe X x Y y
  exact ⟨a.central,fun j hj => a.flat j (hj.trans (Nat.pow_le_pow_right (by omega) (by decide)))⟩

theorem FamilyRules.later [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74350000)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (ne : A₁.Nonempty) (level₀ : invPower t i₀ ≤ level P A₁)
    (l : lateCost (finrank ℝ E) t i₀ ≤ A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^13311000) (X⁻¹*Y) ∧
      invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨F,o,m,b⟩ := late_clique big ne r level₀ l
  obtain ⟨B,u,v,w⟩ := (h.restrict o).thin s (fun _ x _ y => e _ (o x) _ (o y))
  obtain ⟨X,x,Y,y,n,f⟩ := detect_hit big s B id ((h.restrict (u.trans o)).short_tail big) v dim
    (Nat.lt_of_mul_lt_mul_right (m.trans_le w))
  exact ⟨X,o (u x),Y,o (u y),f,b _ (u x) _ (u y) n⟩

end

/-! The cost of the clique fits in half the initial entropy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem late_price {i H : ℕ} (big : 120000000 ≤ t) (p : 0 < d)
    (s : d*t^27187900 ≤ H) (l : i ≤ 13865444) : lateCost d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^13314456 := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^13314456+87 ≤ d*t^(13314456+1) := by
    rw [pow_succ t 13314456,← mul_assoc]
    nlinarith only [big,b]
  refine (clique_bill _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ u) (show 2 ≤ t by omega)).trans ?_
  rw [mul_assoc d,← pow_add,mul_assoc d,← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans s

end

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

open Sketch.Spectrum

theorem Platform.late_signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26638940))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : k ≤ 13865444) (lo : 3 ≤ j) (hi : j ≤ 140000) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26638940)) (j+1) (k+1) 6655500 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.later z.units e z.big z.dim v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((late_price z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTailAdvance -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Renewal at the common cutoff for the later interval and spreading. -/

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

def LateAdvance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 130000 → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i ≤ 13865441, k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4) 6655500

theorem Platform.late_advance (v : Platform (relatives s B) T t n
      (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (g : ProbeSpace t) (rate : Rate b₀ w e) (pay : CountAt (relatives s B) T η t j b₀) :
    LateAdvance (relatives s B) T J P t n (reachField η (tower t 26638940)) j w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  intro l lo hi X x light k low u
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26595944 ≤ 26601440))
  have r := Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 200000))) x
  obtain ⟨j₀,t₀⟩ := v.retain z.big g one sym rate y low u sub sep p
  refine ⟨j₀,?_⟩
  intro i b c
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀ i c
  exact v.late_signal m z h (a.kept z.big one sym lo x q₁) q₂ q₃ q₄
    (by omega) (by omega) (by omega)

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTailEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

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

theorem LateAdvance.output (h : LateAdvance D T J P t n q j w)
    (r : 3 ≤ l) (h₁ : l ≤ 130000) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ 40000000)
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ 13865445) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m 6655500 := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

end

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

def LateImproves (k m o w : ℕ) : Prop :=
  (m = 0 ∨ 4 ≤ m) ∧ m ≤ 13865445 ∧ k ≤ 40000000 ∧
  k+k+1001 ≤ w+m ∧ 2*min k o+1001 ≤ 10069800+m ∧
  (min k 3810000+min k 3810000+1000)+(min k 3810000+min k 3810000+1000)+1001 ≤ 17868700+m

theorem PowerOptions.late_next (u : PowerOptions D T J P t n q l k o)
    (adv : LateAdvance D T J P t n q (o+o) w)
    (peak : LateAdvance D T J P t n q 13311000 17868700)
    (mid : LateAdvance D T J P t n q 7620000 10069800) (p : SpreadStep D T J P t n q)
    (one : 1 ∈ D) (big : 120000000 ≤ t)
    (lo : 3 ≤ l) (hi : l ≤ 120000) (r : LateImproves k m o w) :
    4 ≤ m ∧ Signal D T J P t n q (l+4) m 6655500 := by
  obtain ⟨X,x,b,c⟩ := u
  obtain ⟨g,h,e,d,f,y⟩ := r
  rcases c with c|⟨v,c⟩|⟨v,b₁,b₂⟩
  · obtain ⟨k₁,k₂⟩ := adv.output (by omega) (by omega) x c e b g h d
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  · have q₁ : min k o ≤ 40000000 := by omega
    obtain ⟨k₁,k₂⟩ := mid.output (by omega) (by omega) x c q₁ (trace_min b v) g h (by omega)
    exact ⟨k₁,k₂.grow one big (by omega)⟩
  have s : TwoTraces J X := by
    refine ⟨b₁.trans (by norm_num),?_⟩
    rw [bias,map_pow] at b₂
    exact b₂.trans (by norm_num)
  obtain ⟨Y,z,u₁,u₂⟩ := p (l+1) (by omega) (by omega) X x s (min k 3810000)
    (by omega) (trace_min b v)
  have q₂ : min k 3810000+min k 3810000+1000 ≤ 40000000 := by clear * - k; omega
  have q₃ : (min k 3810000+min k 3810000+1000)+(min k 3810000+min k 3810000+1000)+1001
      ≤ 17868700+m := y
  exact peak.output (l:=l+2) (m:=m) (by omega) (by omega) z u₁ q₂ u₂ g h q₃

end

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
  ∀ X ∈ normalRange D T q (heightN t 20000*n), LightAt X t 13311000 →
    ¬ invPower t 15337000 ≤ |tau (P.starProjection*op X)|

theorem late_bound [Nontrivial E]
    (a : LateAdvance D T J P t n q 13311000 17868700)
    (b : LateAdvance D T J P t n q 7620000 10069800)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^73899000 < finrank ℝ E) : LateBound D T P t n q := by
  intro X x l raw
  have first := a.output (m:=13600000) (by decide) (by decide)
    x l (by decide : 15337000 ≤ 40000000) raw (by decide) (by decide) (by decide)
  have step {l k m : ℕ} (u : Signal D T J P t n q l k 6655500)
      (r : 3 ≤ l) (z : l ≤ 120000) (d : LateImproves k m 6655500 17868700) :=
    (u.balance h s v big g base one high r (by omega) (by decide)).late_next
      a a b p one big r z d
  have k₁ := step first.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 13600000 10500000 6655500 17868700)
  have k₂ := step k₁.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 10500000 4300000 6655500 17868700)
  have k₃ := step k₂.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 4300000 0 6655500 17868700)
  exact (by decide : ¬4 ≤ 0) k₃.1

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthQuietBoth -/

/-! Control the two parts of the complex trace by inserting a commuting rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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
    (w : Shield (relatives s B) t n (reachField η (tower t 26638940)) Q P)
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t 26638940)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 10000*n))
    (b : TwoTraces J X) :
    |tau (P.starProjection*op X)| ≤ invPower t 7668000 ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t 7668000 := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  have small (Z : Rot E) (phase : ∀ Y, Commute J (op Y) → ⁅Z,Y⁆ = ⁅X,Y⁆) :
      |tau (P.starProjection*op Z)| ≤ invPower t 7668000 := by
    apply le_of_not_gt
    intro hi
    obtain ⟨i,r,j,f⟩ := comm_atom z.big (by decide : 7668000 ≤ 7700000) c hi.le p y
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

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTestSeed -/

/-! Test a projected mean against a rotation commuting with the conjugators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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
    (big : 120000000 ≤ t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op (W*X))|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 70000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big lo (h.trans (mean_test (W:=W) ne ?_))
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
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op (W*X))|)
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
  have seed := scr.seed_test big one pair.small.sub sub ne comm lo h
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
  exact ⟨C,z.trans sub,sep,unpack_size r ((a.trans b).trans y),odds_lower tp p f⟩

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthRaise -/

/-! Pass a phase-sensitive trace through the middle count and the later power iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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
    (v : Platform (relatives s B) T t n (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (g : ProbeSpace t) (pay : CountAt (relatives s B) T η t 7620000 17110204)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 1000*n))
    (light : LightAt X t 7620000) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y))
    (u : invPower t 9639000 ≤ |tau (P.starProjection*op (W*X))|) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26638940)) 1002 9500000 6655500 := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26595944 ≤ 26601440))
  have r := Nat.mul_le_mul_right n (height_le z.big (by decide : 1000 ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by decide : 1000 ≤ 200000))) x
  have t₀ := v.retain_test z.big g one sym rate_middle y comm (by decide : 9639000 ≤ 40000000)
    u sub sep p
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀.2 9499996 (by decide)
  exact v.late_signal m z h (a.kept z.big one sym (by decide : 3 ≤ 1000) x q₁) q₂ q₃ q₄
    (by decide) (by decide) (by decide)

theorem Signal.too_large [Nontrivial E] (first : Signal D T J P t n q 1002 9500000 6655500)
    (a : LateAdvance D T J P t n q 13311000 17868700)
    (b : LateAdvance D T J P t n q 7620000 10069800)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^73899000 < finrank ℝ E) : False := by
  have step {l k m : ℕ} (u : Signal D T J P t n q l k 6655500)
      (r : 3 ≤ l) (z : l ≤ 120000) (d : LateImproves k m 6655500 17868700) :=
    (u.balance h s v big g base one high r (by omega) (by decide)).late_next
      a a b p one big r z d
  have k₂ := step first (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 9500000 4300000 6655500 17868700)
  have k₃ := step k₂.2 (by decide) (by decide)
    (by unfold LateImproves; decide : LateImproves 4300000 0 6655500 17868700)
  exact (by decide : ¬4 ≤ 0) k₃.1

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthFine -/

/-! Two projected trace bounds when there is no short scalar return. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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

theorem Platform.clear_light [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t 26638940)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 1000*n))
    (avoid : ∀ i : ℕ, 0 < i → i ≤ t^7620021 → bias J (X^i) ≤ 1/100) :
    LightAt X t 7620000 := by
  have one : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  have valid : 3810000 ≤ 3810000 ∧ 3810000 ≤ 10138500 := by decide
  have u : ¬ Resonance J (t^(3810000+3810000)) X := by
    rintro ⟨i,w,p⟩
    obtain ⟨e,d⟩ := mem_Icc.mp w
    exact p.not_ge (avoid i e (d.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have pn : 0 < orderTime t 3810000 := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c := h.step z.units a valid one x (by decide : 3 ≤ 1000) (by decide) (r:=1) pn
  rcases power_choice a valid base u c P with small|⟨i,b⟩
  · have f := shifted_light a g v.2.1.trace z.high (by decide : 3810000+3810000 ≤ 73899000) small
    rwa [pow_one] at f
  obtain ⟨_,e,f,f'⟩ := b.strengths a u
  have y := power_inside a valid one x (by decide : 3 ≤ 1000) b.2.1
  have r := range_le one (Nat.mul_le_mul_right n (height_le a (by decide : 1000+1 ≤ 10000))) y
  have w : TwoTraces J (X^i) := by
    refine ⟨f.trans (by norm_num),?_⟩
    rw [bias,map_pow] at f'
    exact f'.trans (by norm_num)
  have l := m.quiet_both z g v.1.pos v.2.1 gain r w
  have d : invPower t 3810000 ≤ invPower t 7668000 := e.trans l.1
  have a₀ : 6000001 ≤ t := by omega
  have hi := invPower_gain a₀ (by decide : 3810000 < 7668000) (by norm_num : (2:ℝ) ≤ 6000001)
  exact False.elim (by linarith only [d,hi,invPower_pos a₀ 7668000])

theorem Platform.fine_trace [Nontrivial E]
    (v : Platform (relatives s B) T t n (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (gain : LateBound (relatives s B) T P t n (reachField η (tower t 26638940)))
    (pay : CountAt (relatives s B) T η t 7620000 17110204)
    (a : LateAdvance (relatives s B) T J P t n (reachField η (tower t 26638940)) 13311000 17868700)
    (b : LateAdvance (relatives s B) T J P t n (reachField η (tower t 26638940)) 7620000 10069800)
    (p₀ : SpreadStep (relatives s B) T J P t n (reachField η (tower t 26638940)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 1000*n))
    (avoid : ∀ i : ℕ, 0 < i → i ≤ t^7620021 → bias J (X^i) ≤ 1/100) :
    |tau (P.starProjection*op X)| ≤ invPower t 9639000 ∧
    |tau (J*P.starProjection*op X)| ≤ invPower t 9639000 := by
  have light := v.clear_light m z g base h gain x avoid
  have one : 1 ∈ relatives s B := rel_one z.ne
  have small (W : Rot E) (comm : ∀ Y ∈ A₁, Commute (op W) (op Y)) :
      |tau (P.starProjection*op (W*X))| ≤ invPower t 9639000 := by
    apply le_of_not_gt
    intro hi
    have u := v.raise_test m z h g pay x light comm hi.le
    exact u.too_large a b h p₀ z.units v.2.1 z.big g base one z.high
  refine ⟨by simpa only [one_mul] using small 1 (fun Y _ => by rw [map_one];exact Commute.one_left _),?_⟩
  rcases (scalar_cases z.units).1 with blank|j
  · rw [blank,zero_mul,zero_mul,map_zero,abs_zero]
    exact (invPower_pos (by have := z.big;omega) _).le
  obtain ⟨W,w⟩ := rotation_of_unit j
  have k := small W (fun Y y => by rw [w];exact word_central z.left (in_range.mp (v.1.small.sub y)).1)
  have c := v.2.1.central m z (show LineScalar J K J from ⟨0,1,0,0,by simp⟩)
  rw [map_mul op,w,←mul_assoc,c] at k
  exact k

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthRenewal -/

/-! The later space supplies the real and complex conditions for all early relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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
    (v : Platform (relatives s B) T t l (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t)
    (apart : heightN t 26120000*n ≤ l)
    (fixed : Fixed ((relatives s B)^(heightN t 150000*n*reachField η (tower t 26638940))) id
        P.starProjection (tower t 25920000)⁻¹)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940)))
    (gain : LateBound (relatives s B) T P t l (reachField η (tower t 26638940)))
    (base : divisorBase ≤ t)
    (hi : HighLaw (relatives s B) T J t l (reachField η (tower t 26638940)))
    (pay : CountAt (relatives s B) T η t 7620000 17110204)
    (r₁ : LateAdvance (relatives s B) T J P t l (reachField η (tower t 26638940)) 13311000 17868700)
    (r₂ : LateAdvance (relatives s B) T J P t l (reachField η (tower t 26638940)) 7620000 10069800)
    (p₀ : SpreadStep (relatives s B) T J P t l (reachField η (tower t 26638940)))
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 145000*n)) :
    Plane.CyclicSecondary P J t X := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have pl : n ≤ l := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) apart
  have e (i : ℕ) (h : i ≤ 2*t^15660000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26638940)) (heightN t 150000*n) := by
    have h₁ := h.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
      (pow_succ' t 15660000).symm)
    have h₂ : 15660001 ≤ t^2 := le_trans (by omega : 15660001 ≤ t)
      (Nat.le_self_pow (by decide) _)
    exact range_le o (move_index b (by decide : 3 ≤ 145000)
      (by decide : 145000 < 150000) h₁ h₂ n) (range_pow o x i)
  have f (i : ℕ) (h : i ≤ t^15660000) : X^i ∈ normalRange (relatives s B) T
      (reachField η (tower t 26638940)) (heightN t 150000*l) :=
    range_le o (Nat.mul_le_mul_left _ pl) (e i (by omega))
  refine ⟨?_,?_,?_⟩
  · constructor
    · have g₀ := range_le o (Nat.mul_le_mul_right n (height_le b (by decide : 145000 ≤ 150000))) x
      exact fixed X (in_range.mp g₀).1
    · exact fun i h z₀ => (high _ (e i h) z₀).trans (by norm_num)
    · intro i h y
      have u := high _ (e i (by omega)) y
      have gap : ‖frame (deviation J (X^i))‖ ≤ 1/10^12 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [deviation_square z.units]
        nlinarith only [u,sq_nonneg (bias J (X^i)-1)]
      obtain ⟨N,a,c,_,d⟩ := v.2.1.approx m z (f i h) (v.mid b (by decide)) v.1.pos
        (v.mid b (by decide)) (LineScalar.of_complex _ _ _) gap
      have hp := v.2.1.full_rank b
      have ep : 0 < finrank ℝ E := finrank_pos
      exact scalar_phase z.units (by omega) a c (word_central z.left (in_range.mp (f i h)).1)
        (v.2.1.preserves m z) d (inv_const b (by decide) (by decide) (by norm_num))
    intro i h a c
    have w : heightN t 150000*n ≤ heightN t 10000*l := by
      exact (Nat.mul_le_mul_right n (height_le b (by decide : 150000 ≤ 26120000))).trans
        (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
    refine m.quiet_both z g v.1.pos v.2.1 gain (range_le o w (e i (by omega))) ⟨a.trans (by norm_num),?_⟩
    rw [bias,map_pow] at c
    exact c.trans (by norm_num)
  · intro i h y
    rw [←pow_add] at h
    have h₂ : 23280021 ≤ t^2 := le_trans (by omega : 23280021 ≤ t)
      (Nat.le_self_pow (by decide) _)
    have w := range_le o (move_index b (by decide : 3 ≤ 145000)
      (by decide : 145000 < 150000) h h₂ n) (range_pow o x i)
    exact (high _ w y).trans (by norm_num)
  intro i h c
  have w : heightN t 150000*n ≤ heightN t 1000*l :=
    (Nat.mul_le_mul_right n (height_le b (by decide : 150000 ≤ 26120000))).trans
      (apart.trans (Nat.le_mul_of_pos_left _ (height_pos _ _)))
  exact v.fine_trace m z g base hi gain pay r₁ r₂ p₀ (range_le o w (e i (by omega))) c

theorem FieldDesign.renewal
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (g : ProbeSpace t) (base : divisorBase ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26595942)
    (high : HighLaw (relatives s B) T J t n (reachField η (tower t 26638940))) :
    CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26638940)) (heightN t 140000*n)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := z.big
  obtain ⟨l,P,μ,A,C,hl,v,f⟩ := m.second_platform z g pn sn
  have h := v.2.1.preserves m z
  have pr : Plane.Preserves P J := fun x => congrArg (fun M : E →L[ℝ] E => M x) h.eq
  have sym := relatives_inv s B
  have pay := m.peak_count z g cp b
  have pay₃ : CountAt (relatives s B) T η t 7620000 17110204 := by
    intro X k w A r sep
    exact m.count_light z g (Prior.middle_bill cp b z.big z.high z.dim) k w r sep
  have spread := m.spreads z g v.1.pos v.2.1
  have amp : TwoGains (relatives s B) T P t l (reachField η (tower t 26638940)) (Nat.log 2 A.card) :=
    ⟨v.amplify a g o sym rate_peak pay,v.amplify a g o sym rate_middle pay₃⟩
  have hi := (m.square z g v.1.pos).high amp v.2.1 spread o a
  have r₁ := v.late_advance m z hi g rate_peak pay
  have r₂ := v.late_advance m z hi g rate_middle pay₃
  have gain := late_bound r₁ r₂ hi spread z.units v.2.1 a g base o z.high
  intro S sub safe thin large
  refine Plane.cyclic_avoids_returns a base z.units pr S id ?_ thin ?_ (v.2.1.full_rank a)
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le)
    (z.dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) large
  · intro X x Y y
    have j := safe _ x _ y
    exact ⟨j.central,j.flat⟩
  intro X x Y y _
  exact v.secondary m z g hl f high gain base hi pay₃ r₁ r₂ spread
    (range_pair a o (relatives_inv s B)
    (by decide : 3 ≤ 140000) (by decide : 140000 < 145000) (sub x) (sub y))

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthFieldEnd -/

/-! The initial choice and all subsequent choices in the same configuration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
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

theorem FieldData.false_of_prior [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : divisorBase ≤ t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    False := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,n,P,μ,A,C,m,v,f,sn,d⟩ := z.selection g old a cp b
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r₀ := m.spreads z g v.1.pos v.2.1
  have hi := (m.square z g v.1.pos).high f v.2.1 r₀ o z.big
  have rep := m.renewal z g base cp b v.1.pos sn hi
  exact (d hi rep).forbid hi r₀ z.units v.2.1 z.big g base o z.high

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end
