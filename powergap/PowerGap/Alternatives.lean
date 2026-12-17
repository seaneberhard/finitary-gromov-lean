/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarFit

/-! The real and complex tests either fit the stated list of scalars or enlarge it. The quaternionic test always fits the list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I} {A : I → Rot E} {r : ℕ}
  {J K Y : E →L[ℝ] E} {τ ε g δ : ℝ}

theorem ScalarTest.real_case (h : ScalarTest s A r τ ε g δ)
    (y : Controlled s A Y ε) :
    Fits Y 0 0 r δ ∨ ∃ P Z, Extension s A r g ε P Z := by
  obtain ⟨T,U,eq,t,symT,u⟩ := y.split
  obtain ⟨a,e⟩ := h.symmetric t symT
  rcases h.last u with f|⟨P,Z,z,_⟩
  · left
    refine ⟨a,0,0,0,?_⟩
    have v := e.sum_sub (show RankError (U-0) (2*r) δ by rwa [sub_zero])
    simpa only [eq,zero_smul,add_zero] using
      v.relax (show 2*r+2*r ≤ 8*r by omega) (show δ+δ ≤ 4*δ by linarith [h.dp])
  exact Or.inr ⟨P,Z,z⟩

theorem ScalarTest.complex_case (h : ScalarTest s A r τ ε g δ)
    (j : Imaginary J) (c : Central s A J) (y : Controlled s A Y ε) :
    Fits Y J 0 r δ ∨ ∃ P K, Extension s A r g ε P K ∧
      P.starProjection*J = J*P.starProjection ∧ K*J = -(J*K) := by
  obtain ⟨T,U,eq,t,symT,u⟩ := y.split
  obtain ⟨a,e⟩ := h.symmetric t symT
  obtain ⟨V,W,eq',v,comm,w,anti,_⟩ := u.split j c
  obtain ⟨b,f⟩ := h.imaginary j c v comm
  rcases h.last w with m|⟨P,K,k,more⟩
  · left
    refine ⟨a,b,0,0,?_⟩
    have z := (e.sum_sub f).sum_sub (show RankError (W-0) (2*r) δ by rwa [sub_zero])
    simpa only [eq,eq',← add_assoc,zero_smul,add_zero] using
      z.relax (show 2*r+2*r+2*r ≤ 8*r by omega) (show δ+δ+δ ≤ 4*δ by linarith [h.dp])
  exact Or.inr ⟨P,K,k,more J anti⟩

theorem ScalarTest.quaternionic_case (h : ScalarTest s A r τ ε g δ)
    (j : Imaginary J) (c : Central s A J) (k : Imaginary K) (d : Central s A K)
    (anti : K*J = -(J*K)) (y : Controlled s A Y ε) :
    Fits Y J K r δ := by
  obtain ⟨T,U,eq,t,symT,u⟩ := y.split
  obtain ⟨a,e⟩ := h.symmetric t symT
  obtain ⟨V,W,eq',v,comm,w,antJ,_⟩ := u.split j c
  obtain ⟨b,f⟩ := h.imaginary j c v comm
  obtain ⟨X,Z,eq'',x,comm',z,antK,zmore⟩ := w.split k d
  obtain ⟨p,m⟩ := h.imaginary k d x comm'
  obtain ⟨q,n⟩ := h.imaginary (j.pair k (by rw [anti,neg_neg])) (c.pair d) z
    (comm_two (zmore J anti antJ) antK)
  refine ⟨a,b,p,q,?_⟩
  have l := ((e.sum_sub f).sum_sub m).sum_sub n
  simpa only [eq,eq',eq'',← add_assoc] using
    l.relax (show 2*r+2*r+2*r+2*r ≤ 8*r by omega) (show δ+δ+δ+δ ≤ 4*δ by linarith)

end BGT.Gap.Power.Rotations
