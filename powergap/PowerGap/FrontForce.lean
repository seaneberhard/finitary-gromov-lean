/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontControlled

/-! Testing the whole supply of words near the identity on the small coordinates during selection. -/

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

open Submodule
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

def Force (s : Finset I) (B : I → Rot E) (q r h p : ℕ) (δ : ℝ) : Prop :=
  Resists s B r h δ ∧
  ∀ t, Shrink s t (2^(r*h)) → ∀ (m : Model E) (Z : Rot E) (f : I → m.Letters),
    Fintype.card m.idx*r ≤ finrank ℝ E →
    Approx t B (fun i => m.act (f i)) Z δ →
    ¬ Capped t m f q p (finrank ℝ E*h)

def Hit (a : Schedule n 1 r 0) (q h p : ℕ) (s₀ : Finset I) (A : I → Rot F) : Prop :=
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Finset I) (B : I → Rot E) (L R : E →ₗᵢ[ℝ] F),
    s ⊆ s₀ ∧ s.Nonempty ∧ q < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
    Tracks s A B L R (a.δ i) ∧ Force s B q r h p (a.τ i)

def Cheap (s : Finset I) (B : I → Rot E) (q r h p : ℕ) (η : ℝ) :=
  ∃ t, Shrink s t (2^fee (finrank ℝ E) r h) ∧ Controlled t B q r h p η

theorem affordable_or_split (big : 80000 ≤ p) (fit : δ ≤ η) (ne : s.Nonempty) (d : r ≤ finrank ℝ E) (pos : 0 ≤ η)
    (miss : q < finrank ℝ E → ¬ Force s B q r h p δ) :
    Cheap s B q r h p η ∨
    ∃ t, Shrink s t (2^(r*h)) ∧ ∃ b ∈ t, ∃ P : Submodule ℝ E,
      r ≤ finrank ℝ P ∧ r ≤ finrank ℝ Pᗮ ∧ Preserves t B (B b) P δ ∧
        Preserves t B (B b) Pᗮ δ := by
  by_cases small : finrank ℝ E ≤ q
  · exact .inl ⟨s,stay ne _,Controlled.stop big d pos (.inl small)⟩
  have no := miss (lt_of_not_ge small)
  by_cases good : Resists s B r h δ
  · left
    by_contra hyp
    refine no ⟨good,?_⟩
    intro t ts m Z f card near price
    have pay : r*h ≤ fee (finrank ℝ E) r h :=
      (Nat.le_add_right _ _).trans (freeze_fee d)
    exact hyp ⟨t,raise_cost ts pay,m,Z,f,card,fun i hi => (near _ hi).trans fit,price⟩
  unfold Resists at good
  push Not at good
  obtain ⟨t,ht,f⟩ := good
  by_cases poor : price t B (1/4000) ≤ 2^(finrank ℝ E*h)
  · obtain ⟨v,g,e⟩ := shrink_cost (R:=B) ht.2.1 (by norm_num : (0:ℝ) ≤ 1/4000) poor
    exact .inl ⟨v,raise_cost (add_cost ht g) (freeze_fee d),Controlled.stop big d pos (.inr e)⟩
  exact .inr ⟨t,ht,f (lt_of_not_ge poor)⟩

end Front
end BGT.Gap.Power.Rotations
