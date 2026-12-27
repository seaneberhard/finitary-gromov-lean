/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMaximumNet

/-! Finite comparison under every isometry preserving the admissible set. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}


omit [FiniteDimensional ℝ G₁] [NormedSpace ℝ G₁]

theorem MaximumNet.cover (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (i : I) (p : P₁ i) : ∃ j ∈ F₁, ‖u₁ i-u₁ j‖ ≤ ρ := by
  classical
  by_contra! a
  have d : i ∉ F₁ := fun v => (a _ v).not_ge (by simpa using rp)
  have v : ∀ j ∈ insert i F₁, P₁ j := by
    intro j h
    rcases mem_insert.mp h with rfl|l
    · exact p
    exact g.good j l
  have r : Rotations.Apart (insert i F₁) (fun x y => ‖u₁ x-u₁ y‖) ρ := by
    intro j h k w ne
    rcases mem_insert.mp h with rfl|l <;> rcases mem_insert.mp w with eq|m
    · exact (ne eq.symm).elim
    · exact a _ m
    · rw [eq]; exact (a _ l).trans_eq (norm_sub_rev _ _)
    exact g.apart _ l _ m ne
  have t := g.maximum _ v r
  rw [card_insert_of_notMem d] at t
  omega

theorem MaximumNet.shift (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (T : I → I) (inj : Function.Injective T) (mem : ∀ i, P₁ i → P₁ (T i))
    (iso : ∀ i j, ‖u₁ (T i)-u₁ (T j)‖ = ‖u₁ i-u₁ j‖)
    {f h : I → ℝ} (fp : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 ≤ h i)
    (w : ∀ i j, ‖u₁ (T i)-u₁ j‖ ≤ ρ → f i ≤ h j) :
    ∑ i ∈ F₁, f i ≤ ∑ i ∈ F₁, h i := by
  classical
  have m : ∀ i ∈ F₁ ∪ F₁.image T, P₁ i := by
    intro i v
    rcases mem_union.mp v with b|c
    · exact g.good i b
    obtain ⟨j,q,rfl⟩ := mem_image.mp c
    exact mem j (g.good _ q)
  have c : Optimal F₁ (F₁ ∪ F₁.image T) (fun i j => ‖u₁ i-u₁ j‖) ρ (fun _ => 1) := by
    refine ⟨subset_union_left,g.apart,?_⟩
    intro v e a
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using
      (Nat.cast_le (α:=ℝ)).mpr (g.maximum v (fun i hi => m _ (e hi)) a)
  simpa only [one_mul] using c.test (Finset.Subset.refl F₁) (fun _ _ => norm_sub_rev _ _)
    (fun i => by simpa using rp) (fun _ _ => zero_le_one) T inj
    (fun i hi => mem_union_right _ (mem_image_of_mem T hi)) iso
    (F:=f) (G:=h) (fun i _ => fp i) (fun i _ => hp i) (fun i _ j _ => w i j)

end Front
end BGT.Gap.Power.Rotations
