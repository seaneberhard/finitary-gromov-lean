/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoListed

/-! Splitting two inputs into ordered coordinates, and removing one of them from a reduced covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}


structure TwoIndex (i j : Ω) : Prop where
  ne : i ≠ j
  all : ∀ k, k = i ∨ k = j

omit [Fintype Ω] in
theorem choose_pair (q : o.card = 2) : ∃ i j : ↥o, TwoIndex i j := by
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp q
  refine ⟨⟨i,by simp⟩,⟨j,by simp⟩,fun e => n (congrArg Subtype.val e),?_⟩
  intro k
  rcases mem_insert.mp k.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

variable {i j : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.swap (h : TwoIndex i j) : TwoIndex j i :=
  ⟨Ne.symm h.ne,fun k => (h.all k).symm⟩

def TwoIndex.coords (h : TwoIndex i j) (D₀ : Type) : (Ω → D₀) ≃ D₀ × D₀ where
  toFun f := (f i,f j)
  invFun x k := if k = i then x.1 else x.2
  left_inv f := by funext k;rcases h.all k with e|e <;> simp [e,Ne.symm h.ne]
  right_inv x := by simp [Ne.symm h.ne]

abbrev leading (i : Ω) : Twin Ω := .inl (.inl i)

def TwoIndex.rest (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {leading i} → D₀) ≃ ((Ω → D₀) × D₀) × D₀ where
  toFun g :=
    ((fun k => g ⟨.inl (.inr k),by simp [leading]⟩,g ⟨.inr (),by simp [leading]⟩),
      g ⟨leading j,by simp [leading,Ne.symm h.ne]⟩)
  invFun x a := match a.val with
    | .inl (.inl _) => x.2
    | .inl (.inr k) => x.1.1 k
    | .inr _ => x.1.2
  left_inv g := by
    funext a
    rcases a with ⟨((k|k)|⟨⟩),p⟩
    · rcases h.all k with rfl|rfl
      · exact (p (mem_singleton_self _)).elim
      · rfl
    · rfl
    · rfl
  right_inv _ := rfl


end Front
end BGT.Gap.Power.Rotations
