/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceTable

/-! Packing forces compression into a low-dimensional real span. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}
  {n k m : ℕ} {H : Submodule ℝ (E →L[ℝ] E)} {ε δ : ℝ}

theorem slice_digits (one : 1 ∈ S) (en : 0 ≤ ε)
    (rich : ∀ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k →
      ∃ U ∈ S, SliceNorm P (offset U) r ∧ OutsideSpan H (innerCorner P (offset U)) ε)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) (l : n ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Rot E) (H : Submodule ℝ (E →L[ℝ] E)),
      Fintype.card A = m^n ∧ finrank ℝ H ≤ n ∧ SliceTable P f (S^(n*m)) H ((n*m:ℕ)*r) δ := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⊥,by simp,by simp,?_,?_,?_⟩
    · simp
    · intro _
      exact ⟨0,zero_mem _,by simpa using (slice_one P)⟩
    · intro _ _ ne; exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨A,fa,f,H,c,h,j⟩ := ih (by omega)
    obtain ⟨U,u,b,o⟩ := rich H (by omega)
    have t : δ+2*((n.succ*m:ℕ)*r)^2 ≤ ε := by
      refine le_trans ?_ room
      gcongr
    rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul] at t
    refine ⟨Fin m × A,inferInstance,fun p => U^(p.1:ℕ)*f p.2,_,?_,o.extend en h,?_⟩
    · rw [Fintype.card_prod,c,Fintype.card_fin,pow_succ']
    · rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul]
      exact j.step one u rn b o t

theorem slice_span (one : 1 ∈ S) (dn : 0 ≤ δ)
    (cap : ∀ D ⊆ S^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U - op V‖) →
      D.card < m^k)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    ∃ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k ∧
      ∀ U ∈ S, SliceNorm P (offset U) r → ∃ A ∈ H, ‖innerCorner P (offset U) - A‖ ≤ ε := by
  by_contra! bad
  have en : 0 ≤ ε := le_trans (by positivity) room
  obtain ⟨A,fa,g,H,c,_,j⟩ := slice_digits (P := P) one en bad rn room le_rfl
  have co : (univ.image g).card = m^k := by
    rw [card_image_of_injOn,card_univ,c]
    intro i _ l _ e
    by_contra ne
    have p := j.apart i l ne
    rw [e,sub_self,norm_zero] at p
    exact dn.not_gt p
  refine co.not_lt (cap _ (image_subset_iff.mpr fun i _ => j.mem i) ?_)
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  exact j.apart i l fun e => ne (congrArg _ e)

end Sketch
end BGT.Gap.Power.Rotations
