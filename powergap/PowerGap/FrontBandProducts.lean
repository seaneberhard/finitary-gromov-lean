/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandTransfer

/-! Lifting a whole product to a product of the original normal words. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}


def HasLifts (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (s : Finset (BandGroup e π₀)) (A T : Finset (Rot E)) (n : ℕ) (δ : ℝ) :=
  ∀ g ∈ s, ∃ X, AtMost A T n X ∧ Tracks e π₀ X g δ

omit [FiniteDimensional ℝ E]

theorem HasLifts.pow (h : HasLifts e π₀ s₁ A₁ T n δ) (l : ℕ) :
    HasLifts e π₀ (s₁^l) A₁ T (l*n) ((l:ℝ)*δ) := by
  induction l with
  | zero =>
    intro g x
    simp only [pow_zero,Finset.mem_one] at x
    subst g
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨1,AtMost.one _ _ _,Tracks.id _ _⟩
  | succ l ih =>
    intro g x
    rw [pow_succ] at x
    obtain ⟨f,a,g,b,rfl⟩ := mem_mul.mp x
    obtain ⟨X,i,j⟩ := ih _ a
    obtain ⟨Y,v,w⟩ := h _ b
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨X*Y,i.mul v,j.mul w⟩

def withReverse {G : Type} [Group G] [DecidableEq G] (s : Finset G) :=
  insert 1 (s ∪ s⁻¹)

theorem HasLifts.sym (h : HasLifts e π₀ s₁ A₁ T n δ) (p : 0 ≤ δ) :
    HasLifts e π₀ (withReverse s₁) A₁ T n δ := by
  intro g x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,AtMost.one _ _ _,(Tracks.id _ _).increase p⟩
  rcases mem_union.mp x with x|x
  · exact h _ x
  obtain ⟨f,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨X,u,w⟩ := h _ y
  exact ⟨X⁻¹,u.inv,w.inv⟩

end Front
end BGT.Gap.Power.Rotations
