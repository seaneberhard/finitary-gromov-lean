/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWindowNet

/-! Extraction of a scale and a common rounding set from the input field data. -/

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


theorem FieldDesign.pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n A C, RangePair (relatives s B) T (reachField η (tower t 22830000)) t n A C := by
  let q := reachField η (tower t 22830000)
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t 22675000; positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  obtain ⟨n,pn,l,v⟩ := slow_window g (fun j => Nat.log 2 (F j).card)
    (lt_of_lt_of_le (by positivity) (u 1 (by decide))) (fun j => (h j).ceiling z.big g z.dim)
  exact ⟨n,F n,F (expandAt t*n),pn,l,h _,h _,u n pn,v⟩

end Front
end BGT.Gap.Power.Rotations
