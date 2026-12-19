/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DivisorScale

/-! The remaining rotation problem after scalar selection. The original alphabet no longer appears. Every cheap partition has a cell on which all scalar tests apply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {A : I → Rot F} {B : I → Rot E} {s u : Finset I}
  {J K : E →L[ℝ] E} {w r t i h : ℕ} {ρ τ ε η : ℝ}
  {L R : E →ₗᵢ[ℝ] F} {p : Stages (finrank ℝ F) r τ}

def ScalarCells (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (r w : ℕ)
    (τ ε η : ℝ) : Prop :=
  ∀ f : I → ℕ, (s.image f).card ≤ 2^w →
    ∃ u ⊆ s, u.Nonempty ∧ (∀ i ∈ u, ∀ j ∈ u, f i = f j) ∧
      ∀ b ∈ u, Rigid u (fun i => op ((B b)⁻¹*B i)) r τ ∧
        ∀ Y, Controlled u (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η

theorem ScalarBlock.cells (a : ScalarBlock s A w ρ p h u B L R J K)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (room : 3*r ≤ finrank ℝ F)
    (ne : u.Nonempty) :
    ScalarCells u B J K r w (τ-4*p.track h) (p.test h) p.error := by
  intro f cost
  obtain ⟨v,sub,d,cheap,c⟩ := select_color f u (fun x => op (A x)) ρ ne
  have use : price u A ρ ≤ 2^w*price v A ρ :=
    cheap.trans (Nat.mul_le_mul_right _ cost)
  exact ⟨v,sub,d,c,fun b hb => ⟨(a.test stable room sub use hb).hard,
    a.scalar v sub use b hb⟩⟩

omit [Finite I] in
theorem ScalarCells.uniform (a : ScalarCells s B J K r w τ ε η) :
    ∃ b ∈ s, Rigid s (fun i => op ((B b)⁻¹*B i)) r τ ∧
      ∀ Y, Controlled s (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η := by
  have m : (s.image (fun _ => (0:ℕ))).card ≤ 2^w := by
    exact (card_le_card (show s.image (fun _ => (0:ℕ)) ⊆ {0} from
      fun _ hx => by obtain ⟨_,_,rfl⟩ := mem_image.mp hx; simp)).trans
        ((card_singleton 0).le.trans (one_le_pow₀ (by decide)))
  obtain ⟨u,sub,⟨b,hb⟩,_,ok⟩ := a _ m
  obtain ⟨r',k⟩ := ok b hb
  refine ⟨b,sub hb,fun P test => r' P (fun i hi => test i (sub hi)),fun Y y => ?_⟩
  exact k Y ⟨y.bound,fun i hi => y.fixed _ (sub hi)⟩

def scalarWidth (t i h q : ℕ) : ℝ :=
  8*(q:ℝ)*scalarTrack t i h + 2*(((2^(t^211350):ℕ):ℝ)^100)⁻¹

structure Ready [DecidableEq (Rot E)] (big : 600001 ≤ t) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E) : Prop where
  scale : Sketch.divisorBase ≤ t
  index : i*t^208400 < t^300000
  stage : h ≤ 2
  dim : finrank ℝ E ≤ t^300000
  rank : t^211498 ≤ finrank ℝ E
  size : 2^(t^422999) ≤ price s B ((weak big).ρ 0)
  bits : 2^(finrank ℝ E*t^211499) ≤ price s B ((weak big).ρ 0)
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  cells : ScalarCells s B J K (t^208400) (t^419690)
    ((strong big).τ i-4*scalarTrack t i h) (scalarTrack t i h*tower t 119425) (tower t 4)⁻¹
  cap : ∀ q : ℕ, 2*q ≤ 2^(t^211350) →
    Cap s B q (2^(t^511504)) (scalarWidth t i h q)

def ReadyBlock (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K

theorem Ready.weak_block [DecidableEq (Rot E)] {big : 600001 ≤ t}
    (a : Ready big i h s B J K)
    (extra : 2^(finrank ℝ E*t^293599) ≤ price s B ((weak big).ρ 0)) :
    ∃ (j : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (u : Finset I) (V : I → Rot F)
      (L R : F →ₗᵢ[ℝ] E), u ⊆ s ∧ Tracks u B V L R ((weak big).δ j) ∧ Weak big j u V :=
  select_weak big a.dim ((pow_pos (by omega : 0 < t) _).trans_le a.rank) extra

end BGT.Gap.Power.Rotations
