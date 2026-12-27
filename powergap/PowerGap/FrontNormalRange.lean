/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridEnd

/-! Two simultaneous word-length constraints permit conjugation by external short words. -/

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


omit [FiniteDimensional ℝ E]

/-- A normal word of length at most n, with both its individual conjugators and
its total word in D of length at most n*q. -/
def normalRange (D T : Finset (Rot E)) (q n : ℕ) :=
  (D^(n*q)).filter (AtMost (D^(n*q)) T n)

theorem in_range :
    X ∈ normalRange D T q n ↔ X ∈ D^(n*q) ∧ AtMost (D^(n*q)) T n X :=
  mem_filter

theorem range_one (one : 1 ∈ D) (T : Finset (Rot E)) (q n : ℕ) :
    1 ∈ normalRange D T q n :=
  in_range.mpr ⟨one_mem_pow one,AtMost.one _ _ _⟩

theorem range_letter (one : 1 ∈ D) (sub : T ⊆ D^q) :
    T ⊆ normalRange D T q 1 := by
  intro V h
  rw [in_range,one_mul]
  exact ⟨sub h,AtMost.letter (one_mem_pow one) h le_rfl⟩

theorem range_le (one : 1 ∈ D) (le : n ≤ m) :
    normalRange D T q n ⊆ normalRange D T q m := by
  intro Y y
  obtain ⟨i,h⟩ := in_range.mp y
  have r := pow_subset_pow_right one (Nat.mul_le_mul_right q le)
  exact in_range.mpr ⟨r i,h.weaken le r⟩

theorem range_inv (sym : D⁻¹ = D) (v : X ∈ normalRange D T q n) :
    X⁻¹ ∈ normalRange D T q n :=
  in_range.mpr ⟨word_inv sym (in_range.mp v).1,(in_range.mp v).2.inv⟩

theorem range_mul (one : 1 ∈ D) (v : X ∈ normalRange D T q n)
    (w : Y ∈ normalRange D T q k) : X*Y ∈ normalRange D T q (n+k) := by
  obtain ⟨i,h⟩ := in_range.mp v
  obtain ⟨j,l⟩ := in_range.mp w
  rw [in_range,add_mul]
  constructor
  · rw [pow_add];exact mul_mem_mul i j
  exact (h.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_right _ _))).mul
    (l.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_left _ _)))

end Front
end BGT.Gap.Power.Rotations
