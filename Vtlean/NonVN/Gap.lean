import Vtlean.NonVN.Diagonal

/-!
# An eigenvalue cutoff with an explicit gap and a positive rank
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Group G]

theorem spectral_gap {n : ℕ} {μ : Fin n → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : ∀ I : Finset (Fin n), ∑ i ∈ I, μ i ≤ 1) :
    ∃ b : ℝ, L/2 ≤ b ∧ b < L ∧ ∀ i, μ i ≤ b ∨ b + L^2/16 ≤ μ i := by
  let N := ⌊2/L⌋₊ + 1
  let b (j : Fin N) := L/2 + j.val*(L^2/16)
  have hlo (j : Fin N) : L/2 ≤ b j := le_add_of_nonneg_right (by positivity)
  have hhi (j : Fin N) : b j < L := by
    have hj : (j.val:ℝ) ≤ 2/L :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hL] at hj
    unfold b
    nlinarith [mul_le_mul_of_nonneg_right hj hL.le]
  have hsep (i j : Fin N) (h : i < j) : b i + L^2/16 ≤ b j := by
    have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold b
    linarith [mul_le_mul_of_nonneg_right hij (sq_nonneg L)]
  by_contra! hn
  choose f hf hg using (fun i => hn (b i) (hlo i) (hhi i))
  have hinj : Function.Injective f := by
    have hlt (i j : Fin N) (hij : i < j) : μ (f i) < μ (f j) :=
      (hg i).trans_le ((hsep i j hij).trans (hf j).le)
    intro i j hij
    exact (show StrictMono (μ ∘ f) from fun _ _ h => hlt _ _ h).injective (congrArg μ hij)
  have hm := hs (Finset.univ.image f)
  rw [Finset.sum_image (Set.injOn_of_injective hinj)] at hm
  have hb : ∑ _ : Fin N, L/2 ≤ 1 :=
    le_trans (Finset.sum_le_sum (fun j _ => (hlo j).trans (hf j).le)) hm
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hb
  have hh : 2/L < (N:ℝ) := by
    rw [show N = ⌊2/L⌋₊ + 1 by rfl,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hL] at hh
  linarith

/-- A nonempty spectral block, separated by a quadratic gap. -/
structure Block (q : E → ℝ) where
  n : ℕ
  e : Fin n → E
  ortho : Orthonormal ℝ e
  diagonal : ∀ z, q z = ∑ i, q (e i)*⟪e i,z⟫^2
  I : Finset (Fin n)
  ne : I.Nonempty
  b : ℝ
  half : level q/2 ≤ b
  above : ∀ i ∈ I, b+(level q)^2/16 ≤ q (e i)
  below : ∀ i ∉ I, q (e i) ≤ b

theorem FiniteEnergy.block {q : E → ℝ} (h : FiniteEnergy q) (hp : 0 < level q) :
    Nonempty (Block q) := by
  obtain ⟨n,e,he,hd⟩ := h.diagonal
  obtain ⟨b,hb,hb',hs⟩ := spectral_gap (μ:=fun i => q (e i)) hp (h.trace he)
  let I := Finset.univ.filter (fun i => b < q (e i))
  have hi (i) : i ∈ I ↔ b < q (e i) := by simp [I]
  have hn : I.Nonempty := by
    by_contra hne
    apply hb'.not_ge
    have h₀ : 0 ≤ b := by linarith
    apply FiniteEnergy.level_le h₀
    intro z
    rw [hd z]
    apply le_trans _ (mul_le_mul_of_nonneg_left (bessel he Finset.univ z) h₀)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_of_not_gt fun hgt => hne ⟨i,(hi i).mpr hgt⟩
  exact ⟨⟨n,e,he,hd,I,hn,b,hb,fun i hi' => (hs i).resolve_left ((hi i).mp hi').not_ge,
    fun i hi' => le_of_not_gt fun hgt => hi' ((hi i).mpr hgt)⟩⟩

namespace Block
variable {q : E → ℝ} (d : Block q)

theorem mass : d.I.card*level q/2 ≤ ∑ i ∈ d.I, q (d.e i) := by
  calc
    _ = ∑ _i ∈ d.I, level q/2 := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => by linarith [d.above i hi,d.half,sq_nonneg (level q)]

end Block

end Vtlean.NonVN
