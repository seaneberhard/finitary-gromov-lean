/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnWindow

/-! A common power range for all pairs, conditional on the high-bias dichotomy. -/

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


theorem Platform.mid (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (l : j ≤ 1000000) : heightN t j*n ≤ heightN t 22690000 :=
  (Nat.mul_le_mul_right n (height_le big l)).trans
    (v.1.span.trans (height_le big (by decide)))

theorem Platform.rules (v : Platform (relatives s B) T t n
      (reachField η (tower t 22830000)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 22830000)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 22830000))
      (heightN t 140000*n)) :
    FamilyRules J t G₀ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have a (X : Rot E) (x : X ∈ G₀) (Y : Rot E) (y : Y ∈ G₀) :=
    range_pair b o (relatives_inv s B) (by decide : 3 ≤ 140000) (by decide : 140000 < 145000)
      (u x) (u y)
  constructor
  · exact fun X x Y y => h _ (range_le o
      (Nat.mul_le_mul_right n (height_le b (by decide : 145000 ≤ 150000))) (a X x Y y))
  intro X x Y y
  have r := a X x Y y
  refine ⟨word_central z.left (in_range.mp r).1,?_⟩
  intro i i₀ hit
  have k : 13200000 ≤ t^2 := by
    exact le_trans (by omega : 13200000 ≤ t) (Nat.le_self_pow (by decide) _)
  have g := range_le o (move_index b (by decide : 3 ≤ 145000) (by decide : 145000 < 150000)
    i₀ k n) (range_pow o r i)
  exact v.flat m z g (v.mid b (by decide)) (h _ g hit)

end Front
end BGT.Gap.Power.Rotations
