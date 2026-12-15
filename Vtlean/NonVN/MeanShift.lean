import Vtlean.CorollaryEighteen
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Information from a change of mean

A finite-sum formulation for the endpoint packing argument. The proof
imports the existing BDCKY entropy estimates from CorollaryEighteen.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Info
open scoped RealInnerProductSpace
variable {Ω J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset Ω} {p q : Ω → ℝ} {f : Ω → E} {V U : ℝ}

structure Law (s : Finset Ω) (p : Ω → ℝ) : Prop where
  nonneg : ∀ x ∈ s, 0 ≤ p x
  mass : ∑ x ∈ s, p x = 1

def mean (s : Finset Ω) (p : Ω → ℝ) (f : Ω → E) := ∑ x ∈ s, p x • f x

def entropy (s : Finset Ω) (p : Ω → ℝ) := -∑ x ∈ s, p x * log (p x)

def kl (s : Finset Ω) (p q : Ω → ℝ) := ∑ x ∈ s, p x * log (p x/q x)

def moment (s : Finset Ω) (p : Ω → ℝ) (f : Ω → E) (a z : E) :=
  ∑ x ∈ s, p x * ⟪z,f x-a⟫^2

/-- Covariance at most V times the identity, in quadratic form. -/
def Variance (s : Finset Ω) (p : Ω → ℝ) (f : Ω → E) (V : ℝ) : Prop :=
  ∀ z, moment s p f (mean s p f) z ≤ V * ‖z‖^2

theorem kl_nonneg (hp : Law s p) (hq : Law s q)
    (habs : ∀ x ∈ s, q x = 0 → p x = 0) : 0 ≤ kl s p q :=
  Vtlean.sum_mul_log_div_nonneg s p q hp.nonneg hq.nonneg habs hp.mass hq.mass

theorem center_sum (hp : Law s p) (f : Ω → E) (a z : E) :
    ∑ x ∈ s, p x * ⟪z,f x-a⟫ = ⟪z,mean s p f - a⟫ := by
  simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,
    hp.mass,one_mul,mean,inner_sum,real_inner_smul_right]

theorem moment_shift (hp : Law s p) (f : Ω → E) (a z : E) :
    moment s p f a z = moment s p f (mean s p f) z + ⟪z,mean s p f - a⟫^2 := by
  let b := mean s p f
  have he : moment s p f a z = moment s p f b z +
      (∑ x ∈ s, p x * ⟪z,f x-b⟫) * (2 * ⟪z,b-a⟫) +
      (∑ x ∈ s, p x) * ⟪z,b-a⟫^2 := by
    unfold moment
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [inner_sub_right]
    ring
  rw [he,center_sum hp,hp.mass]
  simp [b]

/-- Relative entropy controls the squared change in mean. The scalar
Cauchy–Schwarz and Gibbs inequalities here are the archived vtlean results.
Taking the unnormalized direction z avoids choosing a unit vector at zero. -/
theorem mean_shift (hp : Law s p) (hq : Law s q) (habs : ∀ x ∈ s, q x = 0 → p x = 0)
    (hV : 0 ≤ V) (hpv : Variance s p f V) (hqv : Variance s q f V)
    (hu : ‖mean s p f - mean s q f‖^2 ≤ U) :
    ‖mean s p f - mean s q f‖^2 ≤ 2*(2*V+U)*kl s p q := by
  let a := mean s q f
  let z := mean s p f - a
  have hk := kl_nonneg hp hq habs
  have hU : 0 ≤ U := (sq_nonneg _).trans hu
  change ‖z‖^2 ≤ _
  by_cases he : z = 0
  · rw [he,norm_zero]
    norm_num
    positivity
  have hh := Vtlean.chiSq_cauchySchwarz_bound s p q (fun x => ⟪z,f x-a⟫)
    hp.nonneg hq.nonneg habs hp.mass hq.mass
  simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs,center_sum hp,center_sum hq] at hh
  change (⟪z,z⟫ - ⟪z,a-a⟫)^2 ≤ _ at hh
  rw [sub_self,inner_zero_right,sub_zero,real_inner_self_eq_norm_sq] at hh
  change (‖z‖^2)^2 ≤ 2*kl s p q*(moment s p f a z + moment s q f a z) at hh
  have hpp : moment s p f a z ≤ (V+U)*‖z‖^2 := by
    rw [moment_shift hp,add_mul]
    change moment s p f (mean s p f) z + ⟪z,z⟫^2 ≤ _
    rw [real_inner_self_eq_norm_sq, pow_two (‖z‖^2)]
    exact add_le_add (hpv z) (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  have hmain := hh.trans (mul_le_mul_of_nonneg_left (add_le_add hpp (hqv z)) (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr he) 2)
  exact le_trans (le_of_eq (pow_two _).symm) (hmain.trans (le_of_eq (by ring)))

variable {t : Finset J} {w : J → ℝ} {r : J → Ω → ℝ}

/-- Only labels of positive probability need be included. -/
structure Mixture (s : Finset Ω) (t : Finset J) (q : Ω → ℝ) (w : J → ℝ)
    (r : J → Ω → ℝ) : Prop where
  labels : Law t w
  pos : ∀ j ∈ t, 0 < w j
  components : ∀ j ∈ t, Law s (r j)
  mix : ∀ x ∈ s, ∑ j ∈ t, w j * r j x = q x

theorem Mixture.marginal (h : Mixture s t q w r) : Law s q := by
  constructor
  · intro x hx
    rw [←h.mix _ hx]
    exact Finset.sum_nonneg fun j hj =>
      mul_nonneg (h.labels.nonneg j hj) ((h.components j hj).nonneg _ hx)
  · calc
      _ = ∑ x ∈ s, ∑ j ∈ t, w j * r j x := Finset.sum_congr rfl (fun x hx => (h.mix _ hx).symm)
      _ = ∑ j ∈ t, w j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj => by rw [←Finset.mul_sum,(h.components j hj).mass,mul_one]
      _ = 1 := h.labels.mass

theorem Mixture.abs (h : Mixture s t q w r) {j : J} (hj : j ∈ t) :
    ∀ x ∈ s, q x = 0 → r j x = 0 := by
  intro x hx he
  have hu := Finset.single_le_sum (f:=fun i => w i*r i x)
    (fun i hi => mul_nonneg (h.labels.nonneg _ hi) ((h.components _ hi).nonneg x hx)) hj
  rw [h.mix x hx,he] at hu
  exact le_antisymm (nonpos_of_mul_nonpos_right hu (h.pos j hj)) ((h.components j hj).nonneg x hx)

theorem kl_difference (habs : ∀ x ∈ s, q x = 0 → p x = 0) :
    kl s p q = -entropy s p - ∑ x ∈ s, p x*log (q x) := by
  unfold kl entropy
  rw [neg_neg,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : p x = 0
  · simp [h]
  · rw [log_div h (mt (habs x hx) h),mul_sub]

theorem Mixture.information (h : Mixture s t q w r) :
    ∑ j ∈ t, w j * kl s (r j) q = entropy s q - ∑ j ∈ t, w j * entropy s (r j) := by
  have he : ∑ j ∈ t, w j * (∑ x ∈ s, r j x*log (q x)) = -entropy s q := by
    simp only [entropy,neg_neg,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x hx => by rw [←Finset.sum_mul,h.mix x hx])
  calc
    _ = ∑ j ∈ t, (-(w j*entropy s (r j))-w j*(∑ x ∈ s,r j x*log (q x))) :=
      Finset.sum_congr rfl (fun j hj => by rw [kl_difference (h.abs hj),mul_sub,mul_neg])
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,he]; ring

theorem Mixture.nonneg (h : Mixture s t q w r) :
    0 ≤ entropy s q - ∑ j ∈ t, w j * entropy s (r j) := by
  rw [←h.information]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (h.labels.nonneg _ hj)
    (kl_nonneg (h.components _ hj) h.marginal (h.abs hj))

/-- Information from a change of mean, with the mutual information
written as the entropy before observing the label minus the expected
entropy afterwards. This form telescopes on a tree of conditional laws. -/
theorem Mixture.mean_shift (h : Mixture s t q w r) (hV : 0 ≤ V)
    (hq : Variance s q f V) (hr : ∀ j ∈ t, Variance s (r j) f V)
    (hu : ∀ j ∈ t, ‖mean s (r j) f - mean s q f‖^2 ≤ U) :
    ∑ j ∈ t, w j * ‖mean s (r j) f - mean s q f‖^2 ≤
      2*(2*V+U)*(entropy s q - ∑ j ∈ t, w j * entropy s (r j)) := by
  rw [←h.information,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_left_comm (2*(2*V+U))]
  exact mul_le_mul_of_nonneg_left
    (Info.mean_shift (h.components j hj) h.marginal (h.abs hj) hV (hr _ hj) hq (hu _ hj))
    (h.labels.nonneg j hj)

end Info

end Vtlean.NonVN
