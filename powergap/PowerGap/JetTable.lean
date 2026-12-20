/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetSeparation

/-! Add a digit of length m. The quadratic remainder depends only on the sum of all the lengths used. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

variable {I : Type} {f : I → Rot E}

omit [DecidableEq (Rot E)] in
theorem digit_jet {i : Fin m} (u : ‖offset U‖ ≤ r) (v : RotJet V A s) :
    RotJet (U^(i:ℕ)*V) (((i:ℕ):ℝ) • offset U + A) (m*r+s) := by
  refine (((jet_letter u).pow i).mul v).extend (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le)
    ((norm_nonneg _).trans u)

theorem JetTable.step (a : JetTable f (P^n) H s δ)
    (one : 1 ∈ P) (mem : U ∈ P) (u : ‖offset U‖ ≤ r)
    (o : OutsideSpan H (offset U) ε)
    (room : δ+2*((m:ℝ)*r+s)^2 ≤ ε) :
    JetTable (fun p : Fin m × I => U^(p.1:ℕ) * f p.2)
      (P^(m+n)) (H ⊔ ℝ ∙ offset U) (m*r+s) δ := by
  constructor
  · rintro ⟨i,x⟩
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_right one i.isLt.le (pow_mem_pow mem)) (a.mem x)
  · rintro ⟨i,x⟩
    obtain ⟨Y,hY,j⟩ := a.approx x
    exact ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (i.val:ℝ)
      (show offset U ∈ (H ⊔ ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E))
        from (show (ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E)) ≤ H ⊔ ℝ ∙ offset U from le_sup_right) (mem_span_singleton_self _)))
      ((show H ≤ H ⊔ ℝ ∙ offset U from le_sup_left) hY), digit_jet (i := i) u j⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  by_cases e : i = j
  · subst j
    exact (a.apart x y fun h => ne (by rw [h])).trans_le (rot_shift_le _ _ _)
  obtain ⟨Y,hY,c⟩ := a.approx x
  obtain ⟨Z,hZ,b⟩ := a.approx y
  exact (digit_jet (i := i) u c).apart (digit_jet (i := j) u b)
    (o.digit hY hZ fun h => e (Fin.ext h)) room

variable [FiniteDimensional ℝ E]

theorem digits_exists (one : 1 ∈ P) (en : 0 ≤ ε)
    (rich : ∀ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k →
      ∃ U ∈ P, ‖offset U‖ ≤ r ∧ OutsideSpan H (offset U) ε)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) (l : n ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Rot E) (H : Submodule ℝ (E →L[ℝ] E)),
      Fintype.card A = m^n ∧ finrank ℝ H ≤ n ∧ JetTable f (P^(n*m)) H ((n*m:ℕ)*r) δ := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⊥,by simp,by simp,?_,?_,?_⟩
    · simp
    · intro _
      exact ⟨0,zero_mem _,by simpa using (jet_one (E := E))⟩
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
      exact j.step one u b o t

theorem tiny_span (one : 1 ∈ P) (dn : 0 ≤ δ)
    (cap : ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U - op V‖) →
      D.card < m^k)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    ∃ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k ∧
      ∀ U ∈ P, ‖offset U‖ ≤ r → ∃ A ∈ H, ‖offset U - A‖ ≤ ε := by
  by_contra! bad
  have en : 0 ≤ ε := le_trans (by positivity) room
  obtain ⟨A,fa,g,H,c,_,j⟩ := digits_exists one en bad rn room le_rfl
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
