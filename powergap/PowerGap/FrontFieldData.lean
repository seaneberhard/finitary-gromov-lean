/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldFine

/-! Remaining matrix question on one scalar space, after removing the selection parameters and ambient group. -/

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


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


def CommonWords (t p : ℕ) (D : Finset (Rot E)) (J K : E →L[ℝ] E) (η : ℝ) :=
  ∀ k : ℕ, k+30 ≤ t →
    let c := tower t 22830000
    ∃ (P : Submodule ℝ E) (T : Finset (Rot E)), finrank ℝ P ≤ t^53935000 ∧
      forbidden J K P = P ∧
      Fixed D id P.starProjection (η*c^(k+30)) ∧
      Captures D id (t^53935000) (η*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
        Fixed D id Q.starProjection (η*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖

structure FieldData (t p : ℕ) (s : Finset I) (B : I → Rot E)
    (J K : E →L[ℝ] E) (η : ℝ) : Prop where
  big : 120000000 ≤ t
  high : t^53999000 < finrank ℝ E
  dim : finrank ℝ E ≤ t^58260000
  large : tower t 22830000 ≤ (p:ℝ)
  low : (tower t 27187998)⁻¹ ≤ η
  small : η*tower t 22840000 ≤ ((p:ℝ)^24)⁻¹
  ne : s.Nonempty
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  rigid : ∀ u, Shrink s u (2^(t^81122800)) →
    Rigid (relatives u B) (fun U => op U) (t^53935000) (η*tower t 22840000)
  scalar : ∀ u, Shrink s u (2^(t^81122800)) → ∀ b ∈ u, ∀ Y,
    Rotations.Controlled u (fun i => (B b)⁻¹*B i) Y (η*tower t 22840000) →
      Fits Y J K (t^53935000) (tower t 22830000)⁻¹
  words : ∀ u, Shrink s u (2^(t^81122800)) →
    CommonWords t p (relatives u B) J K η
  cover : ∃ C : Finset (E →L[ℝ] E), C.card ≤ 2^(t^100292480) ∧
    ∀ X ∈ (relatives s B)^((2^(t^22830000))*reachField η (tower t 22830000)),
      ∃ A ∈ C, ‖op X-A‖ ≤ 5*(tower t 22830000)⁻¹

def FieldCase (t : ℕ) : Prop :=
  ∃ (p : ℕ) (I : Type) (_ : Finite I) (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E))
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (η : ℝ),
      FieldData t p s B J K η


end Front
end BGT.Gap.Power.Rotations
