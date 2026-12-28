/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGate

/-! Conditional covers along a finite sequence of sets of coordinates. -/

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

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}

variable {U V : m.idx → Prop}

def QuietLink (s : Finset I) (m : Model E) (f : I → m.Letters) (P b : ℕ)
    (U V : m.idx → Prop) : Prop :=
  ∀ {K : Type} [Finite K] (u : Finset K) (Y : K → m.Letters),
    (∀ i ∈ u, Written s f (P^4) (Y i)) →
    (∀ j, U j → ∀ i ∈ u, ud (Y i j) 1 ≤ ((P:ℝ)^8)⁻¹) →
    price u (fun i => m.act (m.mask V (Y i))) (1/4000) ≤ 2^b

def QuietPath (s : Finset I) (m : Model E) (f : I → m.Letters) (P b : ℕ) :
    ℕ → (m.idx → Prop) → (m.idx → Prop) → Prop
  | 0, U, V => QuietLink s m f P b U V
  | k+1, U, V =>
    ∃ J, QuietLink s m f P b U J ∧ QuietPath s m f P b k J V

theorem path_start : QuietPath s m f P b 0 U V ↔ QuietLink s m f P b U V := by
  rw [QuietPath]

theorem path_step : QuietPath s m f P b (k+1) U V ↔
    ∃ J, QuietLink s m f P b U J ∧ QuietPath s m f P b k J V := by
  rw [QuietPath]

theorem QuietLink.relax (a : QuietLink s m f P b U V) (sub : t ⊆ s)
    (more : ∀ j, U j → J j) (cost : b ≤ b') : QuietLink t m f P b' J V := by
  intro K _ u Y w y
  exact (a u Y (fun i hi => (w _ hi).sub sub) (fun j h => y j (more j h))).trans
    (Nat.pow_le_pow_right (by decide) cost)

theorem QuietPath.relax (a : QuietPath s m f P b k U V) (sub : t ⊆ s)
    (more : ∀ j, U j → J j) (cost : b ≤ b') : QuietPath t m f P b' k J V := by
  induction k generalizing U J with
  | zero =>
    rw [QuietPath] at a ⊢
    exact a.relax sub more cost
  | succ k ih =>
    rw [QuietPath] at a ⊢
    obtain ⟨L,h,h'⟩ := a
    exact ⟨L,h.relax sub more cost,ih h' (fun _ h => h)⟩

theorem QuietPath.extend (a : QuietPath s m f P b k U J)
    (z : QuietLink s m f P b J V) : QuietPath s m f P b (k+1) U V := by
  induction k generalizing U with
  | zero =>
    rw [QuietPath] at a
    rw [QuietPath]
    exact ⟨J,a,by rw [QuietPath]; exact z⟩
  | succ k ih =>
    rw [QuietPath] at a ⊢
    obtain ⟨L,h,h'⟩ := a
    exact ⟨L,h,ih h'⟩

theorem Capped.path (a : Capped s m f q P b) (k : ℕ) :
    QuietPath s m f P b k (Flag s m f q) (fun _ => True) := by
  have first : QuietLink s m f P b (Flag s m f q) (fun _ => True) := by
    intro K _ u Y w y
    simp only [Model.mask_all]
    exact a u Y w y
  induction k with
  | zero => rw [QuietPath]; exact first
  | succ k ih =>
    exact ih.extend (first.relax Subset.rfl (fun _ _ => trivial) le_rfl)

end Front
end BGT.Gap.Power.Rotations
