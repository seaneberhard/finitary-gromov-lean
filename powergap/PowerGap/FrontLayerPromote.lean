/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerPanel
public import PowerGap.FrontPairSmall

/-! Pad a path by one test and apply the ordinary single-stage model at the bottom. -/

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
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

omit [Finite I] [FiniteDimensional ℝ E] in
theorem QuietPath.pad {m : Model E} {f : I → m.Letters} {J : m.idx → Prop} {b : ℕ}
    (u : QuietPath s m f p b k J (fun _ => True)) :
    QuietPath s m f p b (k+1) J (fun _ => True) := by
  induction k generalizing J with
  | zero =>
    rw [path_start] at u
    rw [path_step]
    exact ⟨_,u,path_start.mpr (u.relax Subset.rfl (fun _ _ => trivial) le_rfl)⟩
  | succ k ih =>
    rw [path_step] at u ⊢
    obtain ⟨H,x,y⟩ := u
    exact ⟨_,x,ih y⟩

omit [Finite I] [FiniteDimensional ℝ E] in
theorem LayerPanel.promote (x : LayerPanel k s B q z h p δ)
    (size : r ≤ z) (cost : δ ≤ η) : LayerPanel (k+1) s B q r h p η := by
  obtain ⟨m,X,f,c,w,u⟩ := x
  exact ⟨m,X,f,c.imp_left ((Nat.mul_le_mul_left _ size).trans),
    fun i hi => (w i hi).trans cost,u.pad⟩

def LayerBound (t₀ : Finset I) (A : I → Rot F) (n q z h p k c : ℕ) (δ η : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Finset I} {B : I → Rot E} {L R : E →ₗᵢ[ℝ] F}, finrank ℝ E ≤ n → s ⊆ t₀ →
    s.Nonempty → Tracks s A B L R δ →
    ∃ v, Shrink s v (2^(c*finrank ℝ E*h)) ∧ LayerPanel k v B q z h p η

theorem first_bound (miss : ¬ Hit a q h p t₀ A) (big : 80000 ≤ p)
    (cap : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ)
    (sm : r ≤ q) : LayerBound t₀ A n q r h p 0 3 (a.δ 0) (2*σ) := by
  intro E _ _ _ s B L R d sub ne tr
  obtain ⟨v,k,m,Z,f,c,y,u⟩ := lower_panel miss big cap sm d sub ne tr
  exact ⟨v,k,m,Z,f,c,y,u.path 0⟩

end Front
end BGT.Gap.Power.Rotations
