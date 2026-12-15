import Vtlean.NonVN.Products

/-!
# Uniform reduction of generating sets

The factor four comes from rounding 2 log |B| up to the next integer
and adjoining inverses. Removing identity keeps the symmetric ball.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R V : ℝ}

/-- Symmetric alphabet without loops. We use it only as a marking. -/
def symmMark (S : Finset G) : Finset G := by
  classical
  exact (S ∪ S⁻¹).erase 1

@[simp] theorem mem_symmMark {x : G} :
    x ∈ symmMark S ↔ x ≠ 1 ∧ (x ∈ S ∨ x⁻¹ ∈ S) := by
  classical
  simp only [symmMark, Finset.mem_erase, Finset.mem_union, Finset.mem_inv']

theorem symmMark_eq (S : Finset G) : alphabet (symmMark S) = alphabet S := by
  ext x
  simp only [mem_alphabet, mem_symmMark, inv_inv]
  tauto

theorem symmMark_inv (S : Finset G) : ∀ x ∈ symmMark S, x⁻¹ ∈ symmMark S := by
  intro x hx
  simp only [mem_symmMark, inv_ne_one, inv_inv] at *
  exact ⟨hx.1,hx.2.symm⟩

theorem symmMark_gen (hS : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (symmMark S : Set G) = ⊤ := by
  apply top_unique
  rw [← hS, Subgroup.closure_le]
  intro x hx
  by_cases he : x = 1
  · exact he.symm ▸ (Subgroup.closure (symmMark S : Set G)).one_mem
  · exact Subgroup.subset_closure (mem_symmMark.mpr ⟨he,.inl hx⟩)

theorem symmMark_card (S : Finset G) : (symmMark S).card ≤ 2 * S.card := by
  classical
  unfold symmMark
  refine (Finset.card_erase_le.trans (Finset.card_union_le _ _)).trans ?_
  rw [Finset.card_inv,two_mul]

theorem symmMark_ball (S : Finset G) (r : ℝ) : ball (symmMark S) r = ball S r := by
  simp only [ball, symmMark_eq]

theorem binary_cosets {J : Subgroup G} {t : G} (ht : t ∉ J) :
    ∀ i < 2, ∀ j < 2, (t ^ (i : ℕ))⁻¹ * t ^ (j : ℕ) ∈ J → i = j := by
  intro i hi j hj
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [ht]

/-- Build a binary cube in the ball unless a smaller submarking already
generates the whole group. This does not choose a minimal presentation. -/
theorem generator_cube (hS : Subgroup.closure (S : Set G) = ⊤)
    (m : ℕ) (h : ∀ T : Finset G, T ⊆ S → T.card < m → Subgroup.closure (T : Set G) ≠ ⊤) :
    ∃ T A : Finset G, T ⊆ S ∧ T.card ≤ m ∧ A.card = 2 ^ m ∧
      (∀ x ∈ A, x ∈ Subgroup.closure (T : Set G)) ∧ A ⊆ ball S m := by
  classical
  induction m with
  | zero => exact ⟨∅,{1},by simp⟩
  | succ m ih =>
    obtain ⟨T,A,hT,hn,ha,hj,hb⟩ := ih (fun T ht hcard => h T ht (by omega))
    let J := Subgroup.closure (T : Set G)
    have ex : ∃ t ∈ S, t ∉ J := by
      by_contra! he
      have le : Subgroup.closure (S : Set G) ≤ J := (Subgroup.closure_le J).mpr (fun _ hx => he _ hx)
      rw [hS] at le
      exact (h T hT (by omega)) (top_unique le)
    obtain ⟨t,ht,hout⟩ := ex
    let K := Subgroup.closure (↑(insert t T : Finset G) : Set G)
    have hK : J ≤ K := Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert t T))
    have htK : t ∈ K := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    refine ⟨insert t T,(Finset.range 2 ×ˢ A).image (fun p : ℕ × G => t ^ p.1 * p.2),
      Finset.insert_subset ht hT,(Finset.card_insert_le t T).trans (Nat.succ_le_succ hn),?_,?_,?_⟩
    · rw [Finset.card_image_iff.mpr (product_inj J t 2 A hj (binary_cosets hout)),
        Finset.card_product, Finset.card_range, ha, pow_succ']
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact K.mul_mem (K.pow_mem htK i) (hK (hj x (Finset.mem_product.mp hp).2))
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      have hi : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hm : t ^ i ∈ ball S 1 := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp
        · simpa using (show t ∈ ball S 1 from subset_ball le_rfl ht)
      rw [Nat.cast_succ, add_comm]
      exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) hm (hb (Finset.mem_product.mp hp).2)

theorem half_le_log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem shrink_generators (hS : Subgroup.closure (S : Set G) = ⊤)
    (hV : 0 ≤ V) (hr : 2*V + 1 ≤ R) (hv : log ((ball S R).card : ℝ) ≤ V) :
    ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧
      (∀ x ∈ T, x⁻¹ ∈ T) ∧ 1 ∉ T ∧ (T.card : ℝ) ≤ 4*V ∧
      ∀ r : ℝ, ball T r ⊆ ball S r := by
  let m := ⌊2 * V⌋₊ + 1
  have hm : (m : ℝ) ≤ R := by
    unfold m
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*V by positivity)]
  have ex : ∃ U : Finset G, U ⊆ S ∧ U.card < m ∧ Subgroup.closure (U : Set G) = ⊤ := by
    by_contra! he
    obtain ⟨T,A,_,_,ha,_,hb⟩ := generator_cube hS m he
    have le := Finset.card_le_card (hb.trans (ball_mono hm))
    rw [ha] at le
    have hcast : (2:ℝ)^m ≤ ((ball S R).card : ℝ) := by exact_mod_cast le
    have hlog := (Real.log_le_log (by positivity) hcast).trans hv
    rw [Real.log_pow] at hlog
    have hlt : 2*V < (m : ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨U,hu,hcard,hgen⟩ := ex
  refine ⟨symmMark U,symmMark_gen hgen,symmMark_inv _,by simp,?_,?_⟩
  · have hu' : (U.card : ℝ) ≤ 2*V :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ hcard)
    have hc : ((symmMark U).card : ℝ) ≤ 2*(U.card : ℝ) := by exact_mod_cast symmMark_card U
    linarith
  · intro r
    rw [symmMark_ball]
    exact ball_mono_set hu

end Vtlean.NonVN
