/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSelectEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
  t^(i+1)*(t^(i+1)*(2^(d*t^12963456)*2^84+1)^(t^(i+1)))

theorem late_clique [Nontrivial E] (big : 120000000 ≤ t) (ne : G₀.Nonempty)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : invPower t i₀ ≤ level P G₀)
    (l : lateCost (finrank ℝ E) t i₀ ≤ G₀.card) :
    ∃ F ⊆ G₀, 2^(finrank ℝ E*t^12963456)*2^84 < F.card ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y →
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
    ReturnFamily J (heightN t 25488000) (t^12960000) (invPower t 32400) A₁ id := by
  intro X x Y y
  have a := h.safe X x Y y
  exact ⟨a.central,fun j hj => a.flat j (hj.trans (Nat.pow_le_pow_right (by omega) (by decide)))⟩

theorem FamilyRules.later [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (ne : A₁.Nonempty) (level₀ : invPower t i₀ ≤ level P A₁)
    (l : lateCost (finrank ℝ E) t i₀ ≤ A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^12960000) (X⁻¹*Y) ∧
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
    (s : d*t^27187900 ≤ H) (l : i ≤ 14216444) : lateCost d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^12963456 := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^12963456+87 ≤ d*t^(12963456+1) := by
    rw [pow_succ t 12963456,← mul_assoc]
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
      (reachField η (tower t 26268770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26268770)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26268770))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : k ≤ 14216444) (lo : 3 ≤ j) (hi : j ≤ 140000) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26268770)) (j+1) (k+1) 6480000 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.later z.units e z.big z.dim v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((late_price z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
