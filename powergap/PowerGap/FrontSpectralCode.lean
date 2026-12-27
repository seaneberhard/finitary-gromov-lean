/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCosTotal

/-! Partition a finite real spectrum at all its wide gaps. -/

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


def upperCuts (v : ι → ℝ) (ρ x : ℝ) :=
  {y : ℝ | x ≤ y ∧ ∀ i, v i ≤ y ∨ y+ρ ≤ v i}

theorem cut_close {x₁ x₂ : ℝ} (v : ι → ℝ) (ρ : ℝ)
    (h : upperCuts v ρ x₁ = upperCuts v ρ x₂)
    (p : 0 ≤ ρ) : x₂ ≤ x₁+((Fintype.card ι:ℝ)+1)*ρ := by
  by_contra! ne
  have ex (i : Fin (Fintype.card ι+1)) :
      ∃ k, x₁+(i.val:ℝ)*ρ < v k ∧ v k < x₁+(i.val:ℝ)*ρ+ρ := by
    by_contra! r
    have w : x₁+(i.val:ℝ)*ρ ∈ upperCuts v ρ x₁ := by
      refine ⟨le_add_of_nonneg_right (by positivity),fun j => ?_⟩
      exact or_iff_not_imp_left.mpr fun l => r j (lt_of_not_ge l)
    rw [h] at w
    have d : (i.val:ℝ) ≤ (Fintype.card ι:ℝ)+1 := by exact_mod_cast i.isLt.le
    linarith only [w.1,ne,mul_le_mul_of_nonneg_right d p]
  choose f a b using ex
  have strict : StrictMono (fun i => v (f i)) := by
    intro i j ij
    have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    change v (f i) < v (f j)
    linarith only [b i,a j,mul_le_mul_of_nonneg_right k p]
  have g := Fintype.card_le_of_injective f
    (fun i j z => strict.injective (congrArg v z))
  rw [Fintype.card_fin] at g
  omega

def specCode (v : ι → ℝ) (ρ : ℝ) (i : ι) := upperCuts v ρ (v i)

theorem spec_near {i j : ι} (h : specCode c₁ ρ i = specCode c₁ ρ j) (p : 0 ≤ ρ) :
    |c₁ i-c₁ j| ≤ ((Fintype.card ι:ℝ)+1)*ρ := by
  rw [abs_le]
  constructor <;> linarith only [cut_close c₁ ρ h p,cut_close c₁ ρ h.symm p]

omit [Fintype ι] in
theorem spec_apart {i j : ι} (h : specCode c₁ ρ i ≠ specCode c₁ ρ j) :
    ρ ≤ |c₁ i-c₁ j| := by
  by_contra! p
  rw [abs_lt] at p
  refine h (Set.ext fun x => ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨?_,a.2⟩⟩)
  · rcases a.2 j with b|b
    · exact b
    linarith only [p.1,a.1,b]
  · rcases a.2 i with b|b
    · exact b
    linarith only [p.2,a.1,b]

end Front
end BGT.Gap.Power.Rotations
