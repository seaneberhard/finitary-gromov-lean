/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Source
public import PowerGap.Score

/-! A controlled bias at the identity puts a maximum of a scalar
coefficient in the interior of the permutation window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks BGT.Gap.Power.Wave

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N l : ℕ} {A δ L : ℝ} {W : Window P ι N}

def center (v : ι → ℝ) (L : ℝ) := (3*L) • direction v

omit [DecidableEq ι] in
theorem center_len (v : ι → ℝ) (p : 0 < L) : len (center v L) ≤ 3*L := by
  rw [center,len_smul,abs_of_pos (by positivity : 0 < 3*L)]
  exact mul_le_of_le_one_right (by positivity) (len_dir v)

omit [DecidableEq ι] in
theorem center_dot (v : ι → ℝ) (p : 0 < len v) :
    center v L ⬝ᵥ v = 3*L*len v := by
  rw [dotProduct_comm,center,dotProduct_smul,smul_eq_mul,dot_dir,dot_self]
  field_simp

omit [DecidableEq ι] in
theorem center_zero (u v : ι → ℝ) (h : u ⬝ᵥ v = 0) :
    center v L ⬝ᵥ u = 0 := by
  rw [dotProduct_comm,center,dotProduct_smul,smul_eq_mul,dot_dir,h,zero_div,mul_zero]

theorem adjoint (σ : Equiv.Perm ι) (x y : ι → ℝ) :
    shift σ.symm *ᵥ x ⬝ᵥ y = x ⬝ᵥ shift σ *ᵥ y := by
  rw [moved_adj,Equiv.symm_symm]

theorem peak (F : Source W A δ) (x : ι → ℝ) (p : 0 < L)
    (low : ∀ g ∈ P.dom^(4*N), |x ⬝ᵥ W.move g F.v| ≤ L * len F.v) :
    ∃ g ∈ P.dom^(2*N), ∀ y ∈ P.dom^(2*N),
      0 ≤ -(shift (W.act g).symm *ᵥ (x+center F.v L) ⬝ᵥ W.jump F.v y) := by
  let f := fun g => (x+center F.v L) ⬝ᵥ W.move g F.v
  have one : (1:G) ∈ P.dom^(4*N) := one_mem_pow W.unit
  obtain ⟨g,hg,maxg⟩ := (P.dom^(4*N)).exists_max_image f ⟨1,one⟩
  have near : g ∈ P.dom^(2*N) := by
    by_contra out
    have base := maxg 1 one
    have left := (abs_le.mp (low 1 one)).1
    have right := (abs_le.mp (low g hg)).2
    have zero := disjoint W F.supp (pow_subset_pow_right W.unit (by omega) hg) out
    unfold f at base
    rw [W.on_center F.supp] at left base
    rw [add_dotProduct,add_dotProduct,center_dot _ F.positive,center_zero _ _ zero] at base
    linarith only [left,right,base,mul_pos p F.positive]
  refine ⟨g,near,?_⟩
  intro y hy
  have a := maxg (g*y) (mem_power_le W.unit near hy (by omega))
  have e : W.move g (W.jump F.v y) = W.move (g*y) F.v - W.move g F.v := by
    rw [W.compose F.supp hg (pow_subset_pow_right W.unit (by omega) hy)]
    simp only [Moves.jump,Moves.move,mulVec_sub]
  rw [adjoint]
  change 0 ≤ -((x+center F.v L) ⬝ᵥ W.move g (W.jump F.v y))
  rw [e,dotProduct_sub,neg_sub,sub_nonneg]
  exact a

omit [DecidableEq ι] in
theorem test_bound {x b v : ι → ℝ}
    (m : len b ≤ 3*L) (h : |x ⬝ᵥ v| ≤ L*len v) :
    |(x+b) ⬝ᵥ v| ≤ 4*L*len v := by
  rw [add_dotProduct]
  apply (abs_add_le _ _).trans
  have r := (dot_le b v).trans (mul_le_mul_of_nonneg_right m (len_nn v))
  linarith only [h,r]

end BGT.Gap.Power.Test
