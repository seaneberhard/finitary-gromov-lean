/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlowWindow

/-! The two maximum packings at a scale where the number of bits changes slowly. -/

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


structure RangePair (D T : Finset (Rot E)) (q t n : ℕ)
    (A C : Finset (Rot E)) : Prop where
  pos : 0 < n
  span : expandAt t*n ≤ heightN t 21000002
  small : BestNet (normalRange D T q n) A (2*gridTheta t)
  large : BestNet (normalRange D T q (expandAt t*n)) C (2*gridTheta t)
  bits : finrank ℝ E*t^27187900 ≤ Nat.log 2 A.card
  slow : testCount t*Nat.log 2 C.card ≤ (testCount t+1)*Nat.log 2 A.card

omit [FiniteDimensional ℝ E] in
theorem BestNet.enough (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sub : T ⊆ D^q) (a : UDSeparated T (1/20000))
    (size : 2^(finrank ℝ E*t^27187900) < T.card) (p : 0 < n)
    (net : BestNet (normalRange D T q n) A₁ (2*gridTheta t)) :
    finrank ℝ E*t^27187900 ≤ Nat.log 2 A₁.card := by
  have low := (grid_fit big g).1
  have ap : UDSeparated T (2*gridTheta t) := by
    intro X x Y y d
    exact lt_trans (by linarith only [low]) (a _ x _ y d)
  have h := size.trans_le (net.bound T ((range_letter one sub).trans (range_le one p)) ap)
  have pos := lt_trans (by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^27187900)) h
  exact (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr h.le

omit [DecidableEq (Rot E)] in
theorem BestNet.ceiling (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^58260000)
    (net : BestNet D A₁ (2*gridTheta t)) :
    Nat.log 2 A₁.card ≤ t^139220000 := by
  have b := range_volume big g dim net.sep
  exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)

end Front
end BGT.Gap.Power.Rotations
