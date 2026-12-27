/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRangeAction

/-! A maximum separated set with the matching operator cover. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)]

structure BestNet (D A : Finset (Rot E)) (δ : ℝ) : Prop where
  sub : A ⊆ D
  sep : UDSeparated A δ
  cover : UDMesh D A δ
  bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card

theorem best_net (D : Finset (Rot E)) (p : 0 ≤ δ) : ∃ A, BestNet D A δ := by
  classical
  let s := D.powerset.filter (fun u => UDSeparated u δ)
  have ne : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [UDSeparated]⟩⟩
  obtain ⟨A,a,h⟩ := exists_max_image s Finset.card ne
  obtain ⟨inD,sep⟩ := mem_filter.mp a
  have sub := mem_powerset.mp inD
  have bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card :=
    fun F f g => h F (mem_filter.mpr ⟨mem_powerset.mpr f,g⟩)
  refine ⟨A,sub,sep,?_,bound⟩
  intro X x
  by_contra! far
  have miss : X ∉ A := by
    intro i
    have f := far _ i
    rw [ud,sub_self,norm_zero] at f
    exact p.not_gt f
  have v : UDSeparated (insert X A) δ := by
    intro Y y Z z d
    rcases mem_insert.mp y with rfl|y' <;> rcases mem_insert.mp z with rfl|z'
    · exact (d rfl).elim
    · exact far _ z'
    · rw [ud,norm_sub_rev];exact far _ y'
    exact sep _ y' _ z' d
  have l := bound _ (insert_subset x sub) v
  rw [card_insert_of_notMem miss] at l
  omega

theorem BestNet.positive (a : BestNet D A₁ δ) (p : D.Nonempty) : 0 < A₁.card := by
  obtain ⟨Y,h⟩ := p
  obtain ⟨X,x,_⟩ := a.cover _ h
  exact card_pos.mpr ⟨X,x⟩

end Front
end BGT.Gap.Power.Rotations
