/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Model

/-! A new alphabet whose normalized displacements are tiny admits a
full new ball inside the old short ball. At the first exit the permutation
law is still exact, so no accumulation of operator errors is involved. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {r n D : ℕ} {A δ η : ℝ} {W : Window P ι r} {Y : Finset G}

namespace Wave.Source

variable (F : Wave.Source W A δ)

theorem norm_lower : 1 ≤ 2 * len F.v * δ := by
  have e (s : G) : len (W.jump F.v s)^2 = -2 * (F.v ⬝ᵥ W.jump F.v s) := by
    rw [Moves.jump,len_sub_sq,W.move_len,dotProduct_sub,dot_self,
      dotProduct_comm F.v (W.move s F.v)]
    ring
  have h := F.en
  unfold Moves.en at h
  simp_rw [e,P.mul,← P.dot_mean] at h
  have b := (dot_le F.v (W.drift F.v)).trans
    (mul_le_mul_of_nonneg_left F.drift (len_nn _))
  change -2 * (F.v ⬝ᵥ W.drift F.v) = 1 at h
  linarith only [(abs_le.mp b).1,h]

theorem inside {x : G} (hx : x ∈ P.dom^(8*r)) (cost : len (W.jump F.v x) < len F.v) :
    x ∈ P.dom^(2*r) := by
  by_contra out
  apply cost.not_ge
  apply le_of_sq_le_sq _ (len_nn _)
  rw [Moves.jump,len_sub_sq,Wave.disjoint W F.supp hx out,mul_zero,sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem return_ball (sub : Y ⊆ P.dom^(2*r)) (yp : 0 ≤ η)
    (tiny : ∀ y ∈ Y, len (W.jump F.v y) ≤ η) (cost : D*η < len F.v) :
    Y^D ⊆ P.dom^(2*r) := by
  have aux (j : ℕ) (hj : j ≤ D) {x : G} (hx : x ∈ Y^j) :
      x ∈ P.dom^(2*r) ∧ len (W.jump F.v x) ≤ j*η := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero,Finset.mem_one] at hx
      refine ⟨hx ▸ one_mem_pow W.unit,?_⟩
      simp [hx,Moves.jump,W.on_center F.supp]
    | succ j ih =>
      rw [pow_succ] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
      obtain ⟨un,um⟩ := ih (by omega) hu
      have vn := sub hv
      have b : len (W.jump F.v (u*v)) ≤ ((j+1:ℕ):ℝ)*η := by
        rw [W.jump_mul F.supp (pow_subset_pow_right W.unit (by omega) un)
          (pow_subset_pow_right W.unit (by omega) vn),Nat.cast_succ,add_mul,one_mul]
        apply (len_add _ _).trans
        rw [W.move_len]
        exact add_le_add um (tiny v hv)
      exact ⟨F.inside (mem_power_le W.unit un vn (by omega))
        ((b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) yp)).trans_lt cost),b⟩
  exact fun _ hx => (aux D le_rfl hx).1

end Wave.Source

namespace Compression

variable {S : Finset G} {L k : ℕ}

set_option exponentiation.threshold 25000000

theorem return_cost {x : ℝ} (big : 64 ≤ x) :
    2 * (2*x^5021*(x^22)⁻¹) * (x^5000)⁻¹ < 1 := by
  have p : 0 < x := by linarith
  field_simp
  linarith

theorem restart (M : Compression S L k) (big : 64 ≤ L)
    (sub : Y ⊆ S^(2*L^5020)) (tiny : ∀ y ∈ Y, len (M.O.b y) ≤ ((L:ℝ)^22)⁻¹) :
    Y^(2*L^5021) ⊆ S^(2*L^5020) := by
  have p : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  refine M.F.return_ball sub (by positivity : 0 ≤ ((L:ℝ)^22)⁻¹) tiny ?_
  push_cast
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((L:ℝ)^5000)⁻¹)
  have a := M.F.norm_lower
  have b := return_cost (by exact_mod_cast big : 64 ≤ (L:ℝ))
  linarith only [a,b]

end Compression

end BGT.Gap.Power
