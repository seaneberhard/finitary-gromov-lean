/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels

/-! Fix an arbitrary prescribed tuple in the weak block and retain enough labels for a second recording. Relative words stay close to the prescribed vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t m k b a : ℕ}

theorem power_add (tp : 2 ≤ t) (ha : a < k) (hb : b < k) :
    t^a + t^b ≤ t^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have p : 0 < t := by omega
  calc
    _ ≤ t^j + t^j := Nat.add_le_add (Nat.pow_le_pow_right p (by omega))
      (Nat.pow_le_pow_right p (by omega))
    _ ≤ t^(j+1) := by rw [← two_mul,pow_succ']; exact Nat.mul_le_mul_right _ tp

theorem fixed_cost (big : 600001 ≤ t) (len : m ≤ t^289790) (dim : k ≤ t^300000) :
    (t^4900+3)*(m*k)+t^594000 ≤ t^594700 := by
  have tp : 0 < t := by omega
  have u : t^4900+3 ≤ t^4901 :=
    (Nat.add_le_add_left (by simpa using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  have e := Nat.mul_le_mul u (Nat.mul_le_mul len dim)
  rw [← pow_add,← pow_add] at e
  exact (Nat.add_le_add_right e _).trans (power_add (by omega) (by decide) (by decide))

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s u : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}

theorem word_moves [DecidableEq (E ≃ₗᵢ[ℝ] E)] {δ : ℝ} (v : E)
    (move : ∀ i ∈ u, ∀ j ∈ u, ‖U i v - U j v‖ ≤ δ)
    {q : ℕ} {X : E ≃ₗᵢ[ℝ] E} (mem : X ∈ (relatives u U)^q) :
    ‖X v - v‖ ≤ q*δ := by
  induction q generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at mem
    rw [mem]
    change ‖v-v‖ ≤ _
    simp
  | succ q ih =>
    rw [pow_succ] at mem
    obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_mul.mp mem
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack hz
    have e : ‖(U i).symm (U j v)-v‖ ≤ δ := by
      rw [← (U i).norm_map,map_sub,(U i).apply_symm_apply]
      exact move j hj i hi
    change ‖Y ((U i).symm (U j v)) - v‖ ≤ _
    rw [← sub_add_sub_cancel _ (Y v)]
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub,Y.norm_map,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (ih hy) e

variable [Finite I] [FiniteDimensional ℝ E] {i : ℕ} {big : 600001 ≤ t}

def NoSplitAfter (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (r w : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ u ⊆ s, price s U ρ ≤ 2^w * price u U ρ →
    ∀ b ∈ u, ∀ P : Submodule ℝ E, r ≤ finrank ℝ P → r ≤ finrank ℝ Pᗮ →
      Preserves u U (U b) P τ → Preserves u U (U b) Pᗮ τ → False

theorem no_split_after {n h r w l j : ℕ} {plan : Schedule n h r w}
    (stop : ¬ Splits plan i s U) (sub : u ⊆ s)
    (cheap : price s U (plan.ρ i) ≤ 2^l * price u U (plan.ρ i)) (room : l+j ≤ w) :
    NoSplitAfter u U r j (plan.ρ i) (plan.τ i) := by
  intro v vu keep b hb P d e left right
  refine stop ⟨v,vu.trans sub,?_,b,hb,P,d,e,left,right⟩
  refine cheap.trans ((Nat.mul_le_mul_left _ keep).trans ?_)
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) room)

theorem Weak.fix (h : Weak big i s U) [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (len : m ≤ t^289790) (v : Fin m → E) (small : ∀ j, ‖v j‖ ≤ 1) :
    ∃ u ⊆ s, u.Nonempty ∧ 2^(t^599396) ≤ price u U ((weak big).ρ i) ∧
      NoSplitAfter u U (t^295310) (t^594000) ((weak big).ρ i) ((weak big).τ i) ∧
      ∀ q : ℕ, ∀ X ∈ (relatives u U)^q, ∀ j,
        ‖X (v j)-v j‖ ≤ q*((2:ℝ)^(t^4900))⁻¹ := by
  have tp : 2 ≤ t := by omega
  have ne : s.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^599397)).trans_le
    (h.size.trans (cost_le_card _ _ _)))
  obtain ⟨u,sub,ok,keep,dist⟩ := fix_tuple ne U v small (t^4900) ((weak big).ρ i)
  have room := fixed_cost big len ((Nat.le_add_right _ _).trans h.room)
  refine ⟨u,sub,ok,?_,no_split_after h.stop sub keep room,
    fun _ _ mem j => word_moves (v j) (fun _ hx _ hy => dist _ hx _ hy j) mem⟩
  have bound := h.size.trans keep
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^((t^4900+3)*(m*finrank ℝ E)))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) bound
  exact (Nat.add_le_add_right ((Nat.le_add_right _ _).trans room) _).trans
    (power_add tp (by decide) (by decide))

end BGT.Gap.Power.Rotations
