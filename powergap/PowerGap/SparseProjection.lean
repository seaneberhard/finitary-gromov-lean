/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.VolumeCost
public import PowerGap.MatFrame

/-! A family with small averages cannot have all projections onto a small space large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable {I : Type} {s : Finset I} {f : I → E} {m : ℕ}
open scoped Classical

def SmallAverages (m : ℕ) (s : Finset I) (f : I → E) : Prop :=
  ∀ a ⊆ s, m ≤ a.card → ‖∑ i ∈ a, f i‖ ≤ (a.card:ℝ) / 6

omit [FiniteDimensional ℝ E] in
theorem SmallAverages.at_centre (h : SmallAverages m s f) (a : Finset I) (sub : a ⊆ s)
    (size : m ≤ a.card) (nonempty : a.Nonempty) (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (i : I)
    (w : ∀ k ∈ a, ‖P.starProjection (f i) - P.starProjection (f k)‖ ≤ 1/40) :
    ‖P.starProjection (f i)‖ ≤ 1/5 := by
  have v := (norm_sum_le a (fun k => P.starProjection (f i)-P.starProjection (f k))).trans
    (sum_le_sum w)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ,
    ← map_sum] at v
  have t := (P.starProjection.le_opNorm (∑ k ∈ a, f k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (h a sub size))
  have b := (norm_le_norm_sub_add ((a.card:ℝ) • P.starProjection (f i))
    (P.starProjection (∑ k ∈ a, f k))).trans (add_le_add v t)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
  have r : (0:ℝ) < a.card := by exact_mod_cast card_pos.mpr nonempty
  exact le_of_mul_le_mul_left (by linarith) r

theorem SmallAverages.project (h : SmallAverages m s f) (u : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (P : Submodule ℝ E) (size : 2^(7*finrank ℝ P)*m < s.card) :
    ∃ i ∈ s, ‖P.starProjection (f i)‖ ≤ 1/5 := by
  let g := fun i => P.orthogonalProjectionOnto (f i)
  have small (i : I) (hi : i ∈ s) : ‖g i‖ ≤ 1 :=
    (P.orthogonalProjectionOnto.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) P.orthogonalProjectionOnto_norm_le).trans (u i hi))
  obtain ⟨t,ts,p,q⟩ := net_exists s g (by norm_num : (0:ℝ) ≤ 1/40)
  have k := ball_count (l := 7) t g (by norm_num : (0:ℝ) < 1/80)
    (by norm_num : (1:ℝ)+1/80 ≤ 2^7*(1/80)) (fun _ hi => small _ (ts hi))
    (fun _ hi _ hj ne => (by norm_num : (1:ℝ)/80+1/80 ≤ 1/40).trans (p _ hi _ hj ne).le)
  let F := fun i => s.filter fun l => ‖g i-g l‖ ≤ 1/40
  have sub : s ⊆ t.biUnion F := by
    intro l hl
    obtain ⟨i,hi,c⟩ := q _ hl
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,(norm_sub_rev _ _).le.trans c⟩⟩
  have rich : ∃ i ∈ t, m < (F i).card := by
    by_contra! bad
    have many := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bad))
    rw [sum_const,smul_eq_mul] at many
    exact size.not_ge (many.trans (Nat.mul_le_mul_right _ k))
  obtain ⟨i,hi,b⟩ := rich
  refine ⟨i,ts hi,h.at_centre (F i) (filter_subset _ _) b.le
    (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b)) P i ?_⟩
  intro j hj
  have c : ‖g i-g j‖ ≤ 1/40 := (mem_filter.mp hj).2
  exact c

end Sketch
end BGT.Gap.Power.Rotations
