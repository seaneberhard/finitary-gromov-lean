/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMotionNorm

/-! Lifting words and separated sets through an isometric representation. -/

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

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}


omit [FiniteDimensional ℝ E]

theorem image_word [DecidableEq (Rot E)] (Φ : G →* Rot E) (h : 1 ∈ W₁)
    (s : ∀ g ∈ W₁, g⁻¹ ∈ W₁) (r : W₂ ⊆ W₁)
    (x : X ∈ (symmetric (W₂.image Φ))^p) : ∃ g ∈ W₁^p, Φ g = X := by
  induction p generalizing X with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(map_one Φ).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x ⊢
    obtain ⟨Y,a,Z,b,rfl⟩ := mem_mul.mp x
    obtain ⟨g,u,rfl⟩ := ih a
    have w : ∃ k ∈ W₁, Φ k = Z := by
      rcases mem_insert.mp b with rfl|l
      · exact ⟨1,h,map_one _⟩
      rcases mem_union.mp l with l|l
      · obtain ⟨k,q,rfl⟩ := mem_image.mp l
        exact ⟨k,r q,rfl⟩
      obtain ⟨V,k,rfl⟩ := Finset.mem_inv.mp l
      obtain ⟨j,e,rfl⟩ := mem_image.mp k
      exact ⟨j⁻¹,s _ (r e),map_inv _ _⟩
    obtain ⟨k,t,rfl⟩ := w
    exact ⟨g*k,mul_mem_mul u t,map_mul _ _ _⟩

omit [DecidableEq G] in
theorem image_apart [DecidableEq (Rot E)]
    (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (p : 0 ≤ δ) (w : Phases.Apart D₀ δ W₂) :
    (W₂.image Φ).card = W₂.card ∧ UDSeparated (W₂.image Φ) δ := by
  constructor
  · apply card_image_of_injOn
    intro g a h b z
    by_contra ne
    have r := w g a h b ne
    rw [e,z,sub_self,norm_zero] at r
    exact p.not_gt r
  intro X x Y y ne
  obtain ⟨g,a,rfl⟩ := mem_image.mp x
  obtain ⟨h,b,rfl⟩ := mem_image.mp y
  exact (w g a h b (fun c => ne (congrArg Φ c))).trans_eq (e g h)

end Front
end BGT.Gap.Power.Rotations
