import Vtlean.NonVN.Shrink

/-!
# Generalized Milnor lemma

The finite normal generators have length at most w + 2(m−1).
We keep the exact quadratic cost m(m+w+1) in the original metric.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Subgroup
variable {S T : Finset G} {m : ℕ} {w R : ℝ}

/-- Conventions agree with the right action t^g = g⁻¹ t g in the draft. -/
def conjugates (S T : Finset G) (i : ℕ) : Finset G := by
  classical
  exact (T ×ˢ ball S i).image (fun p => p.2⁻¹ * p.1 * p.2)

@[simp] theorem mem_conjugates {z : G} {i : ℕ} :
    z ∈ conjugates S T i ↔ ∃ t ∈ T, ∃ g ∈ ball S i, g⁻¹*t*g = z := by
  classical
  simp only [conjugates, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro ⟨t,g,⟨ht,hg⟩,rfl⟩
    exact ⟨t,ht,g,hg,rfl⟩
  · rintro ⟨t,ht,g,hg,rfl⟩
    exact ⟨t,g,⟨ht,hg⟩,rfl⟩

theorem conjugates_mono {i j : ℕ} (h : i ≤ j) : conjugates S T i ⊆ conjugates S T j := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  exact mem_conjugates.mpr ⟨t,ht,g,ball_mono (Nat.cast_le.mpr h) hg,rfl⟩

theorem subset_conjugates (S T : Finset G) (i : ℕ) : T ⊆ conjugates S T i := by
  intro t ht
  exact mem_conjugates.mpr ⟨t,ht,1,one_ball _ _,by simp⟩

theorem conjugates_symm (hs : ∀ t ∈ T, t⁻¹ ∈ T) (S : Finset G) (i : ℕ) :
    ∀ t ∈ conjugates S T i, t⁻¹ ∈ conjugates S T i := by
  intro x hx
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hx
  exact mem_conjugates.mpr ⟨_,hs t ht,g,hg,by simp [mul_assoc]⟩

theorem conjugates_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) (i : ℕ) :
    conjugates S T i ⊆ ball S (w+2*i) := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  rw [show w+2*i = (i:ℝ)+w+i by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (Nat.cast_nonneg i) hw (mem_ball_inv hg) (hT ht)) hg

def conjGroup (S T : Finset G) (i : ℕ) := closure (conjugates S T i : Set G)

theorem conjGroup_mono {i j : ℕ} (h : i ≤ j) : conjGroup S T i ≤ conjGroup S T j :=
  closure_mono (Finset.coe_subset.mpr (conjugates_mono h))

theorem conjGroup_le (S T : Finset G) (i : ℕ) :
    conjGroup S T i ≤ normalClosure (T : Set G) := by
  apply (closure_le _).mpr
  intro x hx
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hx
  exact Normal.conj_mem' inferInstance t (subset_normalClosure ht) g

theorem conjugate_next {i : ℕ} {s : G} (hs : s ∈ ball S 1) {t : G} (ht : t ∈ conjGroup S T i) :
    s⁻¹ * t * s ∈ conjGroup S T (i+1) := by
  change t ∈ closure (conjugates S T i : Set G) at ht
  induction ht using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z,hz,g,hg,rfl⟩ := mem_conjugates.mp hy
    apply Subgroup.subset_closure
    apply mem_conjugates.mpr
    exact ⟨z,hz,g*s,by rw [Nat.cast_succ]; exact mem_ball_mul (by positivity) zero_le_one hg hs,
      by simp [mul_assoc]⟩
  | one => simp
  | mul x y _ _ hx hy =>
    simpa only [mul_assoc,mul_inv_cancel_left] using (conjGroup S T (i+1)).mul_mem hx hy
  | inv x _ hx => simpa [mul_assoc] using (conjGroup S T (i+1)).inv_mem hx

theorem conjGroup_stabilizes (hS : closure (S : Set G) = ⊤) {i : ℕ}
    (h : conjGroup S T (i+1) ≤ conjGroup S T i) :
    conjGroup S T i = normalClosure (T : Set G) := by
  have hn : (conjGroup S T i).Normal := by
    rw [← normalizer_eq_top_iff]
    apply top_unique
    rw [← hS, closure_le]
    intro s hs
    have h1 : s ∈ ball S 1 := subset_ball le_rfl hs
    apply mem_normalizer_iff''.mpr
    intro y
    constructor
    · exact fun hy => h (conjugate_next h1 hy)
    · intro hy
      have ha := h (conjugate_next (mem_ball_inv h1) hy)
      simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using ha
  exact le_antisymm (conjGroup_le _ _ _)
    (normalClosure_le_normal (fun _ ht => subset_closure (subset_conjugates S T i ht)))

/-- Successive strict increases provide a cube at the quadratic radius.
At stage i+1 only the new letter costs w+2(i+1). -/
theorem conjugate_cube (hS : closure (S : Set G) = ⊤)
    (hw : 0 ≤ w) (hT : T ⊆ ball S w) (m : ℕ)
    (hneq : ∀ i < m, conjGroup S T i ≠ normalClosure (T : Set G)) :
    ∃ A : Finset G, A.card = 2^m ∧ (∀ x ∈ A, x ∈ conjGroup S T m) ∧
      A ⊆ ball S (m*(m+w+1)) := by
  classical
  induction m with
  | zero => exact ⟨{1},by simp⟩
  | succ m ih =>
    obtain ⟨B,hB,hJ,hb⟩ := ih (fun i hi => hneq i (by omega))
    have ex : ∃ t ∈ conjugates S T (m+1), t ∉ conjGroup S T m := by
      by_contra! he
      exact hneq m (Nat.lt_succ_self m)
        (conjGroup_stabilizes hS ((closure_le _).mpr (fun _ hx => he _ hx)))
    obtain ⟨t,ht,hout⟩ := ex
    let K := conjGroup S T (m+1)
    have htK : t ∈ K := Subgroup.subset_closure ht
    refine ⟨(Finset.range 2 ×ˢ B).image (fun p : ℕ × G => t ^ p.1 * p.2),?_,?_,?_⟩
    · rw [Finset.card_image_iff.mpr (product_inj _ t 2 B hJ (binary_cosets hout)),
        Finset.card_product, Finset.card_range, hB, pow_succ']
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact K.mul_mem (K.pow_mem htK i)
        (conjGroup_mono (Nat.le_succ m) (hJ x (Finset.mem_product.mp hp).2))
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      have hi : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hm : t ^ i ∈ ball S (w + 2*↑(m+1)) := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp
        · simpa only [pow_one] using conjugates_length hw hT (m+1) ht
      rw [show (↑(m+1):ℝ)*(↑(m+1)+w+1) = (w + 2*↑(m+1))+m*(m+w+1) by push_cast; ring]
      exact mem_ball_mul (by positivity) (by positivity) hm (hb (Finset.mem_product.mp hp).2)

/-- Eberhard–Manners, generalized Milnor lemma, with no finiteness,
residual finiteness, or decidable equality assumption on G. -/
theorem milnor (hS : closure (S : Set G) = ⊤)
    (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hcost : (m:ℝ)*(m+w+1) ≤ R) (hvol : (ball S R).card < 2^m) :
    closure (conjugates S T (m-1) : Set G) = normalClosure (T : Set G) := by
  by_cases he : ∃ i < m, conjGroup S T i = normalClosure (T : Set G)
  · obtain ⟨i,hi,h⟩ := he
    exact le_antisymm (conjGroup_le _ _ _) (h.ge.trans (conjGroup_mono (by omega)))
  push Not at he
  obtain ⟨A,hA,_,hb⟩ := conjugate_cube hS hw hT m he
  exact (hvol.not_ge (hA ▸ Finset.card_le_card (hb.trans (ball_mono hcost)))).elim

end Vtlean.NonVN
