import Vtlean.NonVN.Products
import Vtlean.NonVN.Transport

/-!
# Ascent through a short series

A conditional proof of the virtual-nilpotence endpoint. The cyclic
extension theorem is isolated as a proposition, never an axiom.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {K J : Subgroup G} {R d C : ℝ} {S : Finset G}

/-- A cyclic series starting at the trivial group, with its number of
infinite factors. These representatives have no length constraint. -/
inductive CyclicSeries : Subgroup G → ℕ → Prop
  | bot : CyclicSeries ⊥ 0
  | snoc {J K : Subgroup G} {q : ℕ} {t : G} : CyclicSeries J q → J ≤ K →
      (J.subgroupOf K).Normal → CyclicBy J K t → CyclicSeries K (q + cost J K)

/-- A finite-index nilpotent subgroup with a witnessing cyclic series
having at most r infinite factors. No invariance of the count is needed. -/
def BoundedVN (K : Subgroup G) (r : ℕ) : Prop :=
  ∃ N : Subgroup G, N ≤ K ∧ N.relIndex K ≠ 0 ∧ Group.IsNilpotent N ∧
    ∃ q, CyclicSeries N q ∧ q ≤ r

theorem bot_bounded (r : ℕ) : BoundedVN (⊥ : Subgroup G) r :=
  ⟨⊥,le_rfl,by simp,Group.isNilpotent_of_subsingleton,0,.bot,Nat.zero_le _⟩

theorem BoundedVN.finite_step {r : ℕ} (h : BoundedVN J r) (hJK : J ≤ K)
    (hf : J.relIndex K ≠ 0) : BoundedVN K r := by
  obtain ⟨N,hn,hf',hN,hq⟩ := h
  exact ⟨N,hn.trans hJK,Subgroup.relIndex_ne_zero_trans hf' hf,hN,hq⟩

theorem BoundedVN.top {r : ℕ} (h : BoundedVN (⊤ : Subgroup G) r) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N,_,hf,hN,_⟩ := h
  rw [Subgroup.relIndex_top_right] at hf
  exact ⟨N,hN,Subgroup.finiteIndex_iff.mpr hf⟩

def extend (U : Finset G) (t : G) : Finset G := by
  classical
  exact insert t (insert t⁻¹ U)

/-- The exact part of Shalom–Tao's cyclic extension theorem needed here.
It is a hypothesis, restricted to infinite cyclic quotients. The marking
is in the ambient group, which does not change its ball cardinalities. -/
def CyclicExtension (C : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (J K : Subgroup G) (t : G) (U : Finset G)
    (r : ℕ) (d X : ℝ),
    J ≤ K → (J.subgroupOf K).Normal → J.relIndex K = 0 → CyclicBy J K t →
    (∀ x ∈ U, x⁻¹ ∈ U) → Subgroup.closure (U : Set G) = J → BoundedVN J r →
    1 ≤ r → 1 ≤ d → 1 ≤ X →
    ((ball (extend U t) X).card : ℝ) ≤ X ^ d →
    C ^ d * (r : ℝ) ^ C ≤ X → BoundedVN K (r + 1)

theorem common_volume {T : Finset G} (hR : 1 < R)
    (hv : ((ball S R).card : ℝ) ≤ R ^ d) (ht : T ⊆ ball S (short R)) :
    ((ball T (common R)).card : ℝ) ≤ common R ^ (2 * d) := by
  have h1 := transport_id (zero_le_one.trans (one_lt_short hR).le)
    (zero_le_one.trans (one_le_common hR.le)) ht
  have h2 : short R * common R ≤ R := by rw [mul_comm]; exact common_short_le hR.le
  have h3 := Finset.card_le_card (h1.trans (ball_mono h2))
  have he : common R ^ (2 * d) = R ^ d := by
    rw [common, ←Real.rpow_mul (show 0 ≤ R by linarith)]
    ring_nf
  rw [he]
  exact (Nat.cast_le.mpr h3).trans hv

/-- Calibration with explicit C₀ = 10 C. -/
theorem common_threshold {r : ℕ} (hC : 1 ≤ C) (hd : 1 ≤ d) (hR : 1 < R)
    (hL : 10 * C * d ≤ log R) (hr : 1 ≤ r) (hbd : (r : ℝ) ≤ 3 * d) :
    C ^ (2 * d) * (r : ℝ) ^ C ≤ common R := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hc : 0 < C := by linarith
  have hx : 0 < common R := zero_lt_one.trans_le (one_le_common hR.le)
  apply (Real.log_le_log_iff (by positivity) hx).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hc, Real.log_rpow hr',
    log_common hR.le]
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc) (by linarith : 0 ≤ 2 * d)
  have h2 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hr').trans (by linarith : (r : ℝ) - 1 ≤ 3 * d)) hc.le
  nlinarith

theorem short_marking {t : G} (J : Subgroup G) (ht : t ∈ ball S (short R)) :
    extend (inside (ball S (short R)) J) t ⊆ ball S (short R) := by
  classical
  intro x hx
  simp only [extend, Finset.mem_insert, mem_inside] at hx
  rcases hx with rfl | rfl | hx
  · exact ht
  · exact mem_ball_inv ht
  · exact hx.1

/-- One common radius suffices at *every* step. -/
theorem Series.ascend {q : ℕ} (s : Series (ball S (short R)) ⊥ K q)
    (hC : 1 ≤ C) (hST : CyclicExtension.{u} C)
    (hd : 1 ≤ d) (hR : 1 < R) (hL : 10 * C * d ≤ log R)
    (hv : ((ball S R).card : ℝ) ≤ R ^ d) : BoundedVN K (q + 1) := by
  have hL' : 10 * d ≤ log R := by nlinarith
  induction s with
  | refl => exact bot_bounded _
  | @snoc J K q prev step ih =>
    by_cases hz : J.relIndex K = 0
    · obtain ⟨t,ht,hcyc⟩ := step.infinite hz
      have hq := prev.few_infinite hd hR hL' hv
      have hr : (↑(q + 1 : ℕ) : ℝ) ≤ 3 * d := by push_cast; linarith
      have hsym : ∀ x ∈ inside (ball S (short R)) J, x⁻¹ ∈ inside (ball S (short R)) J := by
        intro x hx
        obtain ⟨hx,hj⟩ := mem_inside.mp hx
        exact mem_inside.mpr ⟨mem_ball_inv hx,J.inv_mem hj⟩
      have h := hST J K t (inside (ball S (short R)) J) (q + 1) (2*d) (common R)
        step.le step.normal hz hcyc hsym prev.generates ih (by omega) (by linarith)
        (one_le_common hR.le) (common_volume hR hv (short_marking J ht))
        (common_threshold hC hd hR hL (by omega) hr)
      simpa [cost,hz] using h
    · simpa [cost,hz] using ih.finite_step step.le hz

theorem ascend_top (s : HasSeries (ball S (short R))) (hC : 1 ≤ C)
    (hST : CyclicExtension.{u} C) (hd : 1 ≤ d) (hR : 1 < R) (hL : 10 * C * d ≤ log R)
    (hv : ((ball S R).card : ℝ) ≤ R ^ d) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨q,t⟩ := s
  exact (t.ascend hC hST hd hR hL hv).top

end Vtlean.NonVN
