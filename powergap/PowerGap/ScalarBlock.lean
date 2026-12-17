/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Stages

/-! Selection of a real, complex or quaternionic block. All subsequent restrictions within the remaining budget satisfy the same low-rank scalar conclusion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u v : Finset I} {A : I → Rot F} {B : I → Rot E}
  {w r h : ℕ} {ρ τ : ℝ} {L R : E →ₗᵢ[ℝ] F}
  {p : Stages (finrank ℝ F) r τ} {J K : E →L[ℝ] E}

def ScalarList (J K : E →L[ℝ] E) : Prop :=
  (J = 0 ∧ K = 0) ∨ (Imaginary J ∧ K = 0) ∨
    (Imaginary J ∧ Imaginary K ∧ K*J = -(J*K))

def Robust (u : Finset I) (A : I → Rot F) (B : I → Rot E) (w : ℕ) (ρ : ℝ)
    (J K : E →L[ℝ] E) (r : ℕ) (ε δ : ℝ) : Prop :=
  ∀ v ⊆ u, price u A ρ ≤ 2^w * price v A ρ →
    ∀ b ∈ v, ∀ Y, Controlled v (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r δ

structure ScalarBlock (s : Finset I) (A : I → Rot F) (w : ℕ) (ρ : ℝ) {r : ℕ} {τ : ℝ}
    (p : Stages (finrank ℝ F) r τ) (h : ℕ) (u : Finset I) (B : I → Rot E)
    (L R : E →ₗᵢ[ℝ] F) (J K : E →L[ℝ] E) : Prop extends Retained s A w ρ p h u B L R where
  units : ScalarList J K
  left : Central u B J
  right : Central u B K
  scalar : Robust u A B w ρ J K r (p.test h) p.error

def HasScalarBlock (s : Finset I) (A : I → Rot F) (w : ℕ) (ρ : ℝ) {r : ℕ} {τ : ℝ}
    (p : Stages (finrank ℝ F) r τ) : Prop :=
  ∃ (h : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (u : Finset I) (B : I → Rot E)
    (L R : E →ₗᵢ[ℝ] F) (J K : E →L[ℝ] E), ScalarBlock s A w ρ p h u B L R J K

omit [Finite I] [FiniteDimensional ℝ E] in
theorem central_zero (u : Finset I) (B : I → Rot E) : Central u B 0 :=
  fun _ _ => by rw [zero_mul,mul_zero]

theorem Retained.quaternion (a : Retained s A w ρ p 2 u B L R)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (dim : 3*r ≤ finrank ℝ F)
    (j : Imaginary J) (cj : Central u B J) (k : Imaginary K) (ck : Central u B K)
    (anti : K*J = -(J*K)) :
    HasScalarBlock s A w ρ p := by
  refine ⟨2,E,_,_,_,u,B,L,R,J,K,a,.inr (.inr ⟨j,k,anti⟩),cj,ck,?_⟩
  intro v sub keep b base Y y
  exact (a.test stable dim sub keep base).quaternionic_case j (cj.rebase sub base)
    k (ck.rebase sub base) anti y

theorem Retained.complex (a : Retained s A w ρ p 1 u B L R)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (dim : 3*r ≤ finrank ℝ F)
    (j : Imaginary J) (cj : Central u B J) :
    HasScalarBlock s A w ρ p := by
  by_cases h : Robust u A B w ρ J 0 r (p.test 1) p.error
  · exact ⟨1,E,_,_,_,u,B,L,R,J,0,a,.inr (.inl ⟨j,rfl⟩),cj,central_zero _ _,h⟩
  unfold Robust at h
  push Not at h
  obtain ⟨v,sub,keep,b,base,Y,y,bad⟩ := h
  have cc := cj.rebase sub base
  obtain ⟨P,K,k,m,anti⟩ := ((a.test stable dim sub keep base).complex_case j cc y).resolve_left bad
  obtain ⟨C,L',R',d,ck,extra⟩ := a.extend (by decide) sub keep k
  exact d.quaternion stable dim (j.restrict m) (extra _ j m anti cc)
    k.skew.restrict ck (compress_anti m anti)

theorem scalar_block (stable : NoSplitAfter s A r (3*w) ρ τ)
    (dim : 3*r ≤ finrank ℝ F) (p : Stages (finrank ℝ F) r τ) :
    HasScalarBlock s A w ρ p := by
  have a := retain_start s A w ρ p
  by_cases h : Robust s A A w ρ 0 0 r (p.test 0) p.error
  · exact ⟨0,F,_,_,_,s,A,_,_,0,0,a,.inl ⟨rfl,rfl⟩,central_zero _ _,central_zero _ _,h⟩
  unfold Robust at h
  push Not at h
  obtain ⟨v,sub,keep,b,base,Y,y,bad⟩ := h
  obtain ⟨P,J,j⟩ := ((a.test stable dim sub keep base).real_case y).resolve_left bad
  obtain ⟨B,L,R,d,c,_⟩ := a.extend (by decide) sub keep j
  exact d.complex stable dim j.skew.restrict c

end BGT.Gap.Power.Rotations
