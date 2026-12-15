import Vtlean.NonVN.Rotation
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Finite geometric mixtures of rank-one quadratic forms

Working with finite mixtures permits an exact spectral argument in the
span of the vectors, including for an infinite group.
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

/-- Finite mixture of squares of coordinates, with total trace at most
one. The vectors may lie in an infinite-dimensional space. -/
def FiniteEnergy (q : E → ℝ) : Prop :=
  ∃ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (v : ι → E),
    (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i*‖v i‖^2) ≤ 1 ∧
    ∀ z : E, q z = ∑ i ∈ I, w i*⟪z,v i⟫^2

def level (q : E → ℝ) := sSup (Set.range (fun z => q z/‖z‖^2))

omit [Group G] in
theorem coordinate_bound (z v : E) : ⟪z,v⟫^2 ≤ ‖z‖^2*‖v‖^2 := by
  rw [←sq_abs,←mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

omit [Group G] in
theorem bessel {ι : Type*} {e : ι → E} (he : Orthonormal ℝ e) (I : Finset ι) (z : E) :
    ∑ i ∈ I, ⟪e i,z⟫^2 ≤ ‖z‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using he.sum_inner_products_le (s:=I) z

namespace FiniteEnergy
variable {q g : E → ℝ}

omit [Group G]

theorem zero : FiniteEnergy (fun _ : E => (0:ℝ)) :=
  ⟨E,∅,fun _ => 0,fun _ => 0,by simp⟩

theorem blend (h : FiniteEnergy q) (h' : FiniteEnergy g) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    FiniteEnergy (fun z => t*q z+(1-t)*g z) := by
  obtain ⟨ι,I,w,v,hw,hv,hq⟩ := h
  obtain ⟨κ,J,a,b,ha,hb,hg⟩ := h'
  refine ⟨ι ⊕ κ,I.disjSum J,Sum.elim (fun i => t*w i) (fun j => (1-t)*a j),
    Sum.elim v b,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
    · exact mul_nonneg ht (hw _ hi)
    · exact mul_nonneg (sub_nonneg.mpr ht') (ha _ hj)
  · simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,mul_assoc,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hv ht,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht')]
  · intro z
    simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,hq,hg,mul_assoc,Finset.mul_sum]

theorem nonneg (h : FiniteEnergy q) (z : E) : 0 ≤ q z := by
  obtain ⟨ι,I,w,v,hw,_,hq⟩ := h
  rw [hq]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

theorem bound (h : FiniteEnergy q) (z : E) : q z ≤ ‖z‖^2 := by
  obtain ⟨ι,I,w,v,hw,hv,hq⟩ := h
  rw [hq]
  calc
    _ ≤ (∑ i ∈ I, w i*‖v i‖^2)*‖z‖^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc,mul_comm (‖v i‖^2)]
      exact mul_le_mul_of_nonneg_left (coordinate_bound _ _) (hw _ hi)
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hv

theorem trace (h : FiniteEnergy q) {ι : Type*} {e : ι → E} (he : Orthonormal ℝ e)
    (I : Finset ι) : ∑ i ∈ I, q (e i) ≤ 1 := by
  obtain ⟨κ,J,w,v,hw,hv,hq⟩ := h
  simp_rw [hq]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) hv
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel he I (v j)) (hw j hj)

theorem ratio_bdd (h : FiniteEnergy q) : BddAbove (Set.range (fun z => q z/‖z‖^2)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨z,rfl⟩
  exact div_le_one_of_le₀ (h.bound z) (sq_nonneg _)

theorem level_pos (h : FiniteEnergy q) : 0 ≤ level q := by
  apply le_trans _ (le_csSup h.ratio_bdd (Set.mem_range_self (0:E)))
  simp

omit [InnerProductSpace ℝ E] in
theorem level_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ z, q z ≤ M*‖z‖^2) : level q ≤ M := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  by_cases he : z = 0
  · simpa [he] using hM
  · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr he) _)).mpr (h z)

theorem level_one (h : FiniteEnergy q) : level q ≤ 1 :=
  level_le zero_le_one (fun z => by simpa using h.bound z)

theorem at_level (h : FiniteEnergy q) (z : E) : q z ≤ level q * ‖z‖^2 := by
  by_cases he : z = 0
  · simpa [he] using h.bound z
  · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr he) _)).mp
      (le_csSup h.ratio_bdd (Set.mem_range_self z))

end FiniteEnergy

namespace Rotation
variable (a : Rotation G E) {t : ℝ}

def energy (S : Finset G) (v z : E) : ℝ := avg S fun s => ⟪z,a.delta v s⟫^2

def rotate (S : Finset G) (q : E → ℝ) (z : E) := avg S fun s => q (a.act s⁻¹ z)

def geometric (S : Finset G) (v : E) (t : ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, z => (1/t)*a.energy S v z + (1-1/t)*a.rotate S (geometric S v t n) z

theorem finite_energy (v : E) (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) :
    FiniteEnergy (a.energy S v) :=
  ⟨G,S,uniform S,a.delta v,fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _),hen,fun _ => rfl⟩

theorem finite_rotate (h : Marking S) {q : E → ℝ} (hq : FiniteEnergy q) :
    FiniteEnergy (a.rotate S q) := by
  obtain ⟨ι,I,w,v,hw,hv,he⟩ := hq
  refine ⟨G × ι,S ×ˢ I,fun p => uniform S p.1*w p.2,fun p => a.act p.1 (v p.2),?_,?_,?_⟩
  · intro p hp
    obtain ⟨hs,hi⟩ := Finset.mem_product.mp hp
    exact mul_nonneg (h.law_uniform.nonneg _ hs) (hw _ hi)
  · rw [Finset.sum_product]
    simp only [a.preserves,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,h.law_uniform.mass,one_mul]
    exact hv
  · intro z
    rw [Finset.sum_product]
    simp only [rotate,avg,he,a.pair,mul_assoc,Finset.mul_sum]

theorem finite_geometric (h : Marking S) (v : E)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (ht : 1 ≤ t) (n : ℕ) :
    FiniteEnergy (a.geometric S v t n) := by
  have hp : 0 < t := by linarith
  induction n with
  | zero => exact FiniteEnergy.zero
  | succ n ih =>
    exact (a.finite_energy v hen).blend (a.finite_rotate h ih)
      (by positivity : (0:ℝ) ≤ 1/t) (div_le_one_of_le₀ ht hp.le)

theorem energy_nonneg (S : Finset G) (v z : E) : 0 ≤ a.energy S v z :=
  avg_nonneg (fun _ _ => sq_nonneg _)

theorem rotate_mono (S : Finset G) {p q : E → ℝ} (hp : ∀ z, p z ≤ q z) (z : E) :
    a.rotate S p z ≤ a.rotate S q z := avg_le (fun _ _ => hp _)

theorem geometric_mono (S : Finset G) (v : E) (ht : 1 ≤ t) {m n : ℕ} (hm : m ≤ n) (z : E) :
    a.geometric S v t m z ≤ a.geometric S v t n z := by
  have hp : 0 < t := by linarith
  have hd : 0 ≤ 1-1/t := sub_nonneg.mpr (div_le_one_of_le₀ ht hp.le)
  suffices h : ∀ i : ℕ, ∀ y : E, a.geometric S v t i y ≤ a.geometric S v t (i+1) y by
    exact monotone_nat_of_le_succ (fun i => h i z) hm
  intro i
  induction i with
  | zero =>
    intro y
    rw [geometric,geometric]
    exact add_nonneg (mul_nonneg (by positivity) (a.energy_nonneg S v y))
      (mul_nonneg hd (avg_nonneg (fun _ _ => le_rfl)))
  | succ i ih =>
    intro y
    conv_lhs => rw [geometric]
    conv_rhs => rw [geometric]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.rotate_mono S ih y) hd)

theorem geometric_eq (S : Finset G) (v : E) (ht : 1 ≤ t) (n : ℕ) (z : E) :
    a.energy S v z + (t-1)*a.rotate S (a.geometric S v t n) z =
      t*a.geometric S v t (n+1) z := by
  have hp : 0 < t := by linarith
  rw [geometric]
  field_simp

theorem geometric_residual (S : Finset G) (v : E) (ht : 1 ≤ t) (n : ℕ) (z : E) :
    t*a.geometric S v t (n+1) z ≤
      a.energy S v z + (t-1)*a.rotate S (a.geometric S v t (n+1)) z := by
  rw [←a.geometric_eq _ _ ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (a.rotate_mono S (a.geometric_mono S v ht (Nat.le_succ n)) z) (sub_nonneg.mpr ht))

end Rotation

end Vtlean.NonVN
