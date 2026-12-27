/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSelected

/-! A quantitatively robust block above the compression threshold, with explicit source and target embeddings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q : ℕ} [FiniteDimensional ℝ F] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)}

def Core (G : Finset (Rot F)) (t d h w : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Finset ↥G) (B : ↥G → Rot E)
      (L R : E →ₗᵢ[ℝ] F) (δ τ : ℝ),
    s.Nonempty ∧ t^51000000 < finrank ℝ E ∧ finrank ℝ E ≤ t^d ∧
    (tower t (h-2))⁻¹ ≤ δ ∧ tower t 16999999 * δ ≤ τ ∧ τ ≤ ((duration t w:ℝ)^24)⁻¹ ∧
    Tracks s (fun i => (i:Rot F)) B L R δ ∧
    Resists s B (t^50900000) (t^(h-100)) τ

theorem Case.core (prior : Prior Q w z) (g : Window d h w z) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^(h-1))) (t^d) l c)
    (large : t^51000000 < finrank ℝ F) (cost : t^(d+h) ≤ l) :
    Core G t d h w := by
  obtain ⟨i,E,e₁,e₂,e₃,s,B,L,R,_,ne,lo,hi,tr,strong⟩ := v.select prior g b floor large cost
  obtain ⟨d₁,d₂,d₃⟩ := margins b g (by omega : i*t^50900000 < t^d)
  exact ⟨E,e₁,e₂,e₃,s,B,L,R,_,_,ne,lo,by omega,d₁,d₂,d₃,tr,strong⟩

def Bottleneck (t d h w : ℕ) :=
  ∃ (u : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F)), t ≤ u ∧
    Case G W (2^(t^(h-1))) (t^d) (u^(d+h)) (u^(d+h+4)) ∧
    Economy G (2^(t^(17*w))) (t^51000000) (t^20) (2^(u^(d+h-10))) ∧
    Core G t d h w

end Front
end BGT.Gap.Power.Rotations
