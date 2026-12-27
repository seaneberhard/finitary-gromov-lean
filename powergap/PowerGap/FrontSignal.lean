/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectCost

/-! Short relative words with a nonzero projected signal and no early return. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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

def Signal (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E) (t n q j k : ℕ) : Prop :=
  ∃ X ∈ normalRange D T q (heightN t j*n), ¬ Resonance J (t^13200000) X ∧
    invPower t k ≤ |tau (P.starProjection*op X)|

theorem Platform.signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 22830000)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 22830000))) :
    Signal (relatives s B) T J P t n (reachField η (tower t 22830000)) 100 15560001 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨C,u,e,w⟩ := m.initial z
  have a := (u.trans (range_letter o (m.words.trans (pow_subset_pow_right o z.short_to_law)))).trans
    (range_le o (Nat.mul_pos (height_pos t 50) v.1.pos))
  have r := v.rules m z h (a.trans (range_le o
    (Nat.mul_le_mul_right n (height_le z.big (by decide : 50 ≤ 140000)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.start z.units e z.big z.dim v.2.1.rk w
  exact ⟨_,range_pair z.big o (relatives_inv s B) (by decide) (by decide) (a x) (a y),f,g⟩

theorem Platform.repeat_signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 22830000)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 22830000)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 22830000))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : k ≤ 13850000) (lo : 3 ≤ j) (hi : j ≤ 140000) :
    Signal (relatives s B) T J P t n (reachField η (tower t 22830000)) (j+1) (k+1) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.more z.units e z.big z.dim v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((clique_cost z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end Front
end BGT.Gap.Power.Rotations
