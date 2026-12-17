/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Rigid

/-! A gap among absolute deviations from an order statistic. Only the upper tail needs the no-splitting condition. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {ι : Type} [Fintype ι] {r : ℕ} {g : ℝ}

theorem empty_bin (a : ι → ℝ) (p : 0 < g) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ (Fintype.card ι : ℝ)*g ∧
      ∀ i, a i ≤ h ∨ h+g ≤ a i := by
  by_contra! bad
  have hits (k : Fin (Fintype.card ι + 1)) :
      ∃ i, (k.val : ℝ)*g < a i ∧ a i < (k.val : ℝ)*g+g :=
    bad _ (by positivity) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ k.isLt) p.le)
  choose f l h using hits
  have apart {j k} (lt : j < k) : a (f j) < a (f k) := by
    refine (h j).trans_le (le_trans ?_ (l k).le)
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    exact_mod_cast (show j.val+1 ≤ k.val from lt)
  have inj : Function.Injective f := by
    intro j k eq
    rcases lt_trichotomy j k with lt|same|gt
    · exact ((apart lt).ne (congrArg a eq)).elim
    · exact same
    · exact ((apart gt).ne (congrArg a eq.symm)).elim
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at le
  omega

theorem quantile (a : ι → ℝ) (p : 0 < r) (le : r ≤ Fintype.card ι) :
    ∃ k, #{i | a i < a k} < r ∧ r ≤ #{i | a i ≤ a k} := by
  let w : Finset ι := {k | r ≤ #{i | a i ≤ a k}}
  have has : w.Nonempty := by
    obtain ⟨j,hj,m⟩ := exists_max_image univ a (by
      rw [← card_pos,card_univ]
      omega)
    have eq : ({i | a i ≤ a j} : Finset ι) = (univ : Finset ι) := filter_eq_self.mpr m
    exact ⟨j,mem_filter.mpr ⟨hj,by rw [eq,card_univ]; exact le⟩⟩
  obtain ⟨k,hk,lo⟩ := exists_min_image w a has
  refine ⟨k,?_,(mem_filter.mp hk).2⟩
  by_contra! big
  obtain ⟨j,hj,m⟩ := exists_max_image _ a (card_pos.mp (p.trans_le big))
  have lt := (mem_filter.mp hj).2
  apply lt.not_ge (lo j ?_)
  refine mem_filter.mpr ⟨mem_univ _,big.trans (card_le_card ?_)⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,m i hi⟩

theorem window (a : ι → ℝ) (pos : 0 < r) (le : r ≤ Fintype.card ι) (p : 0 < g)
    (hard : ∀ z, Separated z a g → z.card < r ∨ Fintype.card ι < z.card + r) :
    ∃ (k : ι) (v : Finset ι), v.card < 2*r ∧ Separated v a g ∧
      ∀ i ∉ v, |a i - a k| ≤ (Fintype.card ι : ℝ)*g := by
  classical
  obtain ⟨k,small,many⟩ := quantile a pos le
  obtain ⟨h,hp,hb,gap⟩ := empty_bin (fun i => |a i-a k|) p
  let u : Finset ι := {i | a k+h < a i}
  have top : Separated u a g := by
    intro i hi j hj
    have li := (mem_filter.mp hi).2
    have lj : a j ≤ a k+h := le_of_not_gt fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have hi' := (gap i).resolve_left (by rw [abs_le]; intro t; linarith)
    change h+g ≤ |a i - a k| at hi'
    rw [abs_of_nonneg (by linarith : 0 ≤ a i-a k)] at hi'
    exact le_trans (by linarith : g ≤ a i-a j) (le_abs_self _)
  have big : r ≤ uᶜ.card := many.trans (card_le_card fun i hi => mem_compl.mpr fun hu =>
    (not_lt.mpr ((mem_filter.mp hi).2.trans (le_add_of_nonneg_right hp))) (mem_filter.mp hu).2)
  rw [card_compl] at big
  have tiny : u.card < r := (hard u top).resolve_right (by omega)
  let v : Finset ι := {i | h < |a i-a k|}
  have sub : v ⊆ ({i | a i < a k} : Finset ι) ∪ u := by
    intro i hi
    have h' := (mem_filter.mp hi).2
    by_cases lt : a i < a k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt lt))] at h'
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by linarith⟩)
  have lo (j) (hj : j ∉ v) : |a j-a k| ≤ h :=
    le_of_not_gt fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩)
  refine ⟨k,v,(card_le_card sub).trans_lt ((card_union_le _ _).trans_lt ?_),
    ?_,fun j hj => (lo j hj).trans hb⟩
  · omega
  · intro i hi j hj
    have h' := (gap i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
    have tri : |a i - a k| ≤ |a i-a j| + |a j-a k| := abs_sub_le _ _ _
    linarith [lo j hj]

end BGT.Gap.Power.Rotations
