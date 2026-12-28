/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGate
public import PowerGap.FrontCharge
public import PowerGap.FrontEvasion

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! A large block must resist splitting and have many words quiet on every small complement. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

def PairForce (s : Finset I) (B : I → Rot E) (q r h p : ℕ) (δ : ℝ) : Prop :=
  Resists s B r h δ ∧
  ∀ t, Shrink s t (2^(r*h)) → ∀ (P : Submodule ℝ E), finrank ℝ Pᗮ ≤ q →
    ∀ (Z : Rot E) (η : ℝ), 0 ≤ η → 4*η ≤ δ →
      Preserves t B Z P η → Preserves t B Z Pᗮ η →
        ∀ [DecidableEq (Rot E)], RichCorner t B P p (finrank ℝ E*h)

def PairHit (a : Schedule n 1 r 0) (q h p : ℕ) (s₀ : Finset I) (A : I → Rot F) : Prop :=
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Finset I) (B : I → Rot E) (L R : E →ₗᵢ[ℝ] F),
    s ⊆ s₀ ∧ s.Nonempty ∧ q < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
    Tracks s A B L R (a.δ i) ∧ PairForce s B q r h p (a.τ i)

omit [Finite I] in
theorem RichCorner.sub [DecidableEq (Rot E)] {P : Submodule ℝ E}
    (u : RichCorner t B P p h) (ts : t ⊆ s) : RichCorner s B P p h := by
  obtain ⟨V,x,y,z,w⟩ := u
  refine ⟨V,x.trans (pow_subset_pow_left ?_),y,z,w⟩
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  exact rel_pair (ts hi) (ts hj)

end

/-! Quiet words from the upper block after scalar extraction and a further restriction. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}

variable [Finite I] [DecidableEq (Rot F)]

omit [FiniteDimensional ℝ E] in
theorem PairForce.tracked (h : PairForce s A q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (_big : 80000 ≤ (p:ℝ)) (_tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (_cost : 2*r ≤ finrank ℝ F) (small : finrank ℝ F ≤ finrank ℝ E + q)
    (a : Tracks t A B L R δ) (d : 0 ≤ δ) (fit : 8*δ ≤ ρ) :
    ∃ V ⊆ (relatives t A)^(p^4), UDSeparated V (1/10000) ∧
      2^(finrank ℝ F*y) < V.card ∧
      ∀ X ∈ V, Quiet L.toLinearMap.range X (((p:ℝ)^7)⁻¹) := by
  obtain ⟨i,hi⟩ := sub.2.1
  have sm : finrank ℝ L.toLinearMap.rangeᗮ ≤ q := by
    have rank := LinearMap.finrank_range_of_inj (f:=L.toLinearMap) L.injective
    have := L.toLinearMap.range.finrank_add_finrank_orthogonal
    omega
  exact h.2 t sub _ sm _ (2*δ) (by positivity) (by linarith only [fit])
    (preserve_range a hi) (preserve_complement a d hi)

variable [DecidableEq (Rot E)]

theorem PairForce.constrained (h : PairForce s A q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r ≤ finrank ℝ F) (small : finrank ℝ F ≤ finrank ℝ P + q)
    (a : Tracks t A B L R δ) (d : 0 ≤ δ)
    (b : Preserves t B Z P η) (e : 0 ≤ η) (fit : 8*(δ+2*η) ≤ ρ) :
    ∃ T ⊆ (relatives t B)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ F*y) < T.card ∧ ∀ X ∈ T,
        (∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
        ∃ U ∈ (relatives t A)^(p^4), Shadows L U X ((p:ℝ)^4*(2*δ)) ∧
          Quiet (L.comp P.subtypeₗᵢ).toLinearMap.range U (((p:ℝ)^7)⁻¹) := by
  have low := (quiet_scale big tiny).1
  obtain ⟨D,z⟩ := b.letters e (by linarith)
  obtain ⟨W,u,v,n,w⟩ := h.tracked sub big tiny cost small
    (a.restrict_block Subset.rfl z le_rfl) (by positivity) fit
  obtain ⟨apart,room⟩ := inner_scale big tiny (show δ ≤ ρ by linarith)
  obtain ⟨T,x,j,c,y⟩ := track_packed a d u v (nested L P) w (by positivity)
    (by norm_num : (0:ℝ) ≤ 1/20000) (by rw [Nat.cast_pow]; exact apart)
  refine ⟨T,x,j,n.trans_eq c.symm,?_⟩
  intro X hx
  obtain ⟨U,m,g,k⟩ := y _ hx
  rw [Nat.cast_pow] at g
  refine ⟨?_,U,u m,g,k⟩
  exact fun _ hv => (inner_displacement g k hv).trans
    (mul_le_mul_of_nonneg_right room (norm_nonneg _))

end

end Front
end BGT.Gap.Power.Rotations
