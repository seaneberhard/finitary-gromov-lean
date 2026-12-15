import Vtlean.NonVN.BlockProjection

/-!
# The spectral gap controls the loss of trace

The sum of the squared coordinates of the rotated block on each unit
vector is at most one. Missing mass above the gap is exactly the
squared leakage of the orthonormal family.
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

namespace Block
variable {q : E → ℝ} (d : Block q) (a : Rotation G E)

def weight (s : G) (j : Fin d.n) := ∑ i ∈ d.I, ⟪d.e j,a.act s⁻¹ (d.e i)⟫^2

theorem weight_nonneg (s : G) (j : Fin d.n) : 0 ≤ d.weight a s j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_le (s : G) (j : Fin d.n) : d.weight a s j ≤ 1 := by
  have hu := bessel d.ortho d.I (a.act s (d.e j))
  rw [a.preserves,d.ortho.1,one_pow] at hu
  apply le_trans _ hu
  refine Finset.sum_le_sum (fun i _ => le_of_eq ?_)
  rw [a.pair,inv_inv,real_inner_comm]

theorem weight_sum (s : G) : ∑ j, d.weight a s j ≤ d.I.card := by
  unfold weight
  rw [Finset.sum_comm]
  apply le_trans _ (show ∑ _i ∈ d.I, (1:ℝ) ≤ d.I.card by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [a.preserves,d.ortho.1,one_pow] using
    bessel d.ortho Finset.univ (a.act s⁻¹ (d.e i))

theorem leakage_eq (s : G) : d.leakage a s = ∑ j ∈ d.I, (1-d.weight a s j) := by
  unfold weight leakage
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=d.I) (t:=d.I)]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (a.act s⁻¹ (d.e i)) d.W
  rw [a.preserves,d.ortho.1,one_pow,d.coordinates] at h
  linarith

theorem rotated_sum (s : G) :
    ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i)) = ∑ j, q (d.e j)*d.weight a s j := by
  simp only [weight,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=d.I)]
  exact Finset.sum_congr rfl fun i _ => d.diagonal _

theorem trace_gap (hq : FiniteEnergy q) (s : G) :
    ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i)) ≤
      (∑ i ∈ d.I, q (d.e i)) - (level q)^2/16 * d.leakage a s := by
  let w := d.weight a s
  let γ := (level q)^2/16
  have he :
      ∑ i ∈ d.I, (d.b - q (d.e i) + γ*(1-w i)) ≤ ∑ i, (d.b*w i - q (d.e i)*w i) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ d.I) ?_)
    · refine Finset.sum_le_sum fun i hi => ?_
      have hz : 0 ≤ q (d.e i) - d.b - γ := by unfold γ; linarith [d.above i hi]
      have hw : 0 ≤ 1-w i := sub_nonneg.mpr (d.weight_le a s i)
      nlinarith [mul_nonneg hz hw]
    · intro i _ hi
      rw [←sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (d.below i hi)) (d.weight_nonneg a s i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.sum_sub_distrib (s:=Finset.univ),←Finset.mul_sum] at he
  have hb : 0 ≤ d.b := by linarith [hq.level_pos,d.half]
  have hh : d.b*(∑ i, w i) ≤ d.b*d.I.card := mul_le_mul_of_nonneg_left (d.weight_sum a s) hb
  rw [d.rotated_sum,d.leakage_eq]
  change ∑ j, q (d.e j)*w j ≤ _ - γ*∑ i ∈ d.I, (1-w i)
  linarith only [hh,he]

theorem trace_gain (h : Marking S) (v : E) (hq : FiniteEnergy q)
    {t : ℝ} (ht : 1 ≤ t)
    (hr : ∀ z, t*q z ≤ a.energy S v z + (t-1)*a.rotate S q z) :
    (∑ i ∈ d.I, q (d.e i)) + (t-1)*((level q)^2/16)*avg S (d.leakage a) ≤
      ∑ i ∈ d.I, a.energy S v (d.e i) := by
  have he : avg S (fun s => ∑ i ∈ d.I, q (a.act s⁻¹ (d.e i))) ≤
      avg S (fun s => (∑ i ∈ d.I, q (d.e i)) - (level q)^2/16 * d.leakage a s) :=
    avg_le fun s _ => d.trace_gap a hq s
  rw [avg_sum,avg_sub,avg_const h,avg_mul] at he
  have hi := Finset.sum_le_sum (s:=d.I) (fun i _ => hr (d.e i))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at hi
  unfold Rotation.rotate at hi
  linarith only [hi,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht)]

theorem capture_leak (h : Marking S) (v : E)
    (hen : avg S (fun t => ‖a.delta v t‖^2) = 1) (hq : FiniteEnergy q)
    {t : ℝ} (ht : 2 ≤ t)
    (hr : ∀ z, t*q z ≤ a.energy S v z + (t-1)*a.rotate S q z) :
    d.I.card*level q/2 ≤ avg S (fun s => ‖(d.projection a).P (a.delta v s)‖^2) ∧
    ∀ s ∈ S, t*(level q)^2*((d.projection a).loss s)^2 ≤ 32*S.card := by
  have ht₁ : 1 ≤ t := by linarith
  have he := d.trace_gain a h v hq ht₁ hr
  have hp : 0 ≤ avg S (d.leakage a) := avg_nonneg (fun s _ => d.leakage_nonneg a s)
  have hq' : 0 ≤ ∑ i ∈ d.I, q (d.e i) := Finset.sum_nonneg fun _ _ => hq.nonneg _
  have ht' : 0 ≤ t-1 := sub_nonneg.mpr ht₁
  constructor
  · rw [←d.energy]
    exact d.mass.trans (le_trans (le_add_of_nonneg_right (by positivity)) he)
  · have he' := he.trans ((a.finite_energy v hen.le).trace d.ortho d.I)
    have hu : t*(level q)^2*avg S (d.leakage a) ≤ 32 := by
      linarith only [hq', he',mul_nonneg (sub_nonneg.mpr ht)
        (mul_nonneg (sq_nonneg (level q)) hp)]
    intro s hs
    have hi := (d.loss_sq a s).trans (le_card_avg h (fun s _ => d.leakage_nonneg a s) hs)
    calc
      _ ≤ t*(level q)^2*((S.card:ℝ)*avg S (d.leakage a)) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (by linarith) (sq_nonneg _))
      _ = t*(level q)^2*avg S (d.leakage a)*S.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

end Block

end Vtlean.NonVN
