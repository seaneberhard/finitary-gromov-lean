import Vtlean.NonVN.Cayley
import Vtlean.NonVN.Endpoint

/-!
# Conditional laws of the uniform right walk

Each finite sum here is the real-valued law of the archived vtlean PMF.
The tower identities use its first-step and last-step recursions.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Info
variable {Ω A : Type*}

theorem pmf_zero {s : Finset Ω} {p : PMF Ω}
    (hs : p.support ⊆ (s : Set Ω)) {x : Ω} (hx : x ∉ s) : p x = 0 :=
  by_contra fun he => hx (hs ((p.mem_support_iff x).mpr he))

theorem pmf_law {s : Finset Ω} {p : PMF Ω} (hs : p.support ⊆ (s : Set Ω)) :
    Law s (fun x => (p x).toReal) := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg,?_⟩
  have hh : ∑ x ∈ s, p x = 1 :=
    (tsum_eq_sum (s:=s) (f:=fun x => p x) fun _ hx => pmf_zero hs hx).symm.trans p.tsum_coe
  rw [←ENNReal.toReal_sum (fun x _ => p.apply_ne_top x),hh,ENNReal.toReal_one]

theorem pmf_bind {s : Finset Ω} {p : PMF Ω} (hs : p.support ⊆ (s : Set Ω))
    (f : Ω → PMF A) (y : A) :
    ((p.bind f) y).toReal = ∑ x ∈ s, (p x).toReal * (f x y).toReal := by
  rw [PMF.bind_apply, tsum_eq_sum (s:=s) (fun x hx => by rw [pmf_zero hs hx,zero_mul]),
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top _) ((f x).apply_ne_top _))]
  simp only [ENNReal.toReal_mul]

end Info

namespace Marking
open Info
variable {S : Finset G} (h : Marking S)

def prob (n : ℕ) (x y : G) := (h.graph.walkPMF n x y).toReal

def uniform (S : Finset G) (_ : G) := (S.card : ℝ)⁻¹

include h

theorem law_uniform : Law S (uniform S) := by
  refine ⟨fun _ _ => inv_nonneg.mpr h.card_pos.le,?_⟩
  unfold uniform
  rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ h.card_pos.ne']

theorem step_support (x : G) : (h.graph.stepPMF x).support ⊆ (neighbors S x : Set G) := by
  rw [←h.neighbors_eq]
  intro y hy
  by_contra hn
  have he : weight S x y = 0 := weight_other hn
  have nh := ((h.graph.stepPMF x).mem_support_iff y).mp hy
  apply nh
  change ENNReal.ofReal (weight S x y) = 0
  rw [he,ENNReal.ofReal_zero]

theorem sum_step (x : G) (f : G → ℝ) :
    ∑ y ∈ neighbors S x, (h.graph.stepPMF x y).toReal * f y =
      ∑ t ∈ S, uniform S t * f (x*t) := by
  classical
  unfold neighbors
  rw [Finset.sum_image (mul_right_injective x).injOn]
  exact Finset.sum_congr rfl fun t ht => by rw [h.step_uniform _ ht]; rfl

theorem first_step (n : ℕ) (x y : G) :
    h.prob (n+1) x y = ∑ t ∈ S, uniform S t * h.prob n (x*t) y := by
  unfold prob
  rw [h.graph.walkPMF_succ',pmf_bind (h.step_support x)]
  exact h.sum_step x (fun z => (h.graph.walkPMF n z y).toReal)

theorem walk_support {x : G} {n : ℕ} {r R : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ ball S r) (hlen : r+n ≤ R) :
    (h.graph.walkPMF n x).support ⊆ (ball S R : Set G) := by
  intro y hy
  have hd : (cayley S).dist x y ≤ n := h.graph.support_walkPMF_subset_ball n x hy
  have hm := (h.distance_iff x y (Nat.cast_nonneg n)).mp (Nat.cast_le.mpr hd)
  have hu := ball_mono hlen (mem_ball_mul hr (Nat.cast_nonneg _) hx hm)
  rwa [mul_inv_cancel_left] at hu

theorem walk_support_one (n : ℕ) :
    (h.graph.walkPMF n 1).support ⊆ (ball S (n:ℝ) : Set G) :=
  h.walk_support le_rfl (one_ball _ 0) (by simp)

theorem walk_law (n : ℕ) : Law (ball S (n:ℝ)) (h.prob n 1) :=
  pmf_law (h.walk_support_one n)

omit h in
theorem neighbors_next {n : ℕ} {x : G} (hx : x ∈ ball S (n:ℝ)) :
    neighbors S x ⊆ ball S (↑(n+1)) := by
  classical
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  rw [Nat.cast_succ]
  exact mem_ball_mul (Nat.cast_nonneg _) zero_le_one hx (subset_ball le_rfl ht)

theorem prefix_step (n : ℕ) (f : G → ℝ) :
    ∑ x ∈ ball S (n:ℝ), h.prob n 1 x * (∑ t ∈ S, uniform S t * f (x*t)) =
      ∑ y ∈ ball S (↑(n+1)), h.prob (n+1) 1 y * f y := by
  have he : ∀ x ∈ ball S (n:ℝ), ∑ t ∈ S, uniform S t * f (x*t) =
      ∑ y ∈ ball S (↑(n+1)), (h.graph.stepPMF x y).toReal * f y := by
    intro x hx
    rw [←h.sum_step]
    exact Finset.sum_subset (neighbors_next hx) (fun y _ hy =>
      by rw [pmf_zero (h.step_support x) hy,ENNReal.toReal_zero,zero_mul])
  calc
    _ = ∑ x ∈ ball S (n:ℝ), h.prob n 1 x *
        (∑ y ∈ ball S (↑(n+1)), (h.graph.stepPMF x y).toReal * f y) :=
      Finset.sum_congr rfl fun x hx => by rw [he x hx]
    _ = _ := by
      simp only [Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
      change _ = (((h.graph.walkPMF n 1).bind h.graph.stepPMF) y).toReal * f y
      rw [pmf_bind (h.walk_support_one n)]
      rfl

theorem point_mass (f : G → ℝ) :
    ∑ x ∈ ball S (↑(0:ℕ)), h.prob 0 1 x * f x = f 1 := by
  classical
  have he : ball S (↑(0:ℕ)) = ({1} : Finset G) := by
    simp only [ball,Nat.floor_natCast,pow_zero]; rfl
  rw [he,Finset.sum_singleton]
  change ((PMF.pure (1:G)) 1).toReal * f 1 = _
  simp

theorem remaining {i N : ℕ} {R : ℝ} (hn : (N:ℝ) ≤ R) (hi : i ≤ N)
    {x : G} (hx : x ∈ ball S (i:ℝ)) :
    Law (ball S R) (h.prob (N-i) x) :=
  pmf_law (h.walk_support (Nat.cast_nonneg _) hx
    (by rw [Nat.cast_sub hi]; linarith : (i:ℝ) + ↑(N-i) ≤ R))

def process {N : ℕ} {R : ℝ} (hn : (N:ℝ) ≤ R) :
    Process (ball S R) S (h.prob N 1) (uniform S) G N where
  nodes i := ball S (i:ℝ)
  mass i := h.prob i 1
  obs i x := h.prob (N-i) x
  next x t := x*t
  root := pmf_law (fun _ hy => ball_mono hn (h.walk_support_one _ hy))
  laws i _ := h.walk_law i
  valid _ hi _ hx := h.remaining hn hi hx
  start g := by simpa using h.point_mass (fun x => g (h.prob (N-0) x))
  branches i hi x hx := by
    refine ⟨h.law_uniform,fun _ _ => inv_pos.mpr h.card_pos,?_,?_⟩
    · intro t ht
      apply h.remaining hn hi
      rw [Nat.cast_succ]
      exact mem_ball_mul (Nat.cast_nonneg i) zero_le_one hx (subset_ball le_rfl ht)
    · intro y _
      have he : N-i = N-(i+1)+1 := by omega
      rw [he,h.first_step]
  step i _ := h.prefix_step i

theorem tail_bound {n N : ℕ} {ρ R F V : ℝ} (hn : n ≤ N) (hρ : 0 ≤ ρ)
    (hr : F^2*N ≤ ρ^2) (hvol : log ((ball S R).card:ℝ) ≤ V)
    (A : Finset G) (hA : A ⊆ ball S R) :
    outside A (h.prob n 1) (ball S (ρ/2)) ≤ 2*exp (V-F^2/8) := by
  classical
  cases n with
  | zero =>
    have he : outside A (h.prob 0 1) (ball S (ρ/2)) = 0 := by
      unfold outside
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hu : x = 1
      · simp [hu]
      · change (if x ∈ ball S (ρ/2) then 0 else ((PMF.pure (1:G)) x).toReal) = 0
        simp [PMF.pure_apply,hu]
    rw [he]
    positivity
  | succ n =>
    have hcard : (A.card:ℝ) ≤ exp V := (Nat.cast_le.mpr (Finset.card_le_card hA)).trans
      ((Real.log_le_iff_le_exp (NonVN.card_pos _ _)).mp hvol)
    have he : -((ρ/2)^2)/(2*↑(n+1)) ≤ -(F^2/8) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*↑(n+1))]
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : ((n+1:ℕ):ℝ) ≤ N) (sq_nonneg F)]
    apply (h.tail (Nat.succ_pos n) (by positivity : 0 ≤ ρ/2) A).trans
    calc
      _ ≤ exp V*(2*exp (-(F^2/8))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by rw [sub_eq_add_neg,exp_add]; ring

theorem walk_entropy [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {A : Finset G} {n : ℕ} {x : G} (hs : (h.graph.walkPMF n x).support ⊆ (A : Set G)) :
    entropy A (h.prob n x) = h.graph.entropyAt n 1 := by
  have he : (h.graph.walkPMF n x).toMeasure (A : Set G)ᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete,Set.disjoint_compl_right_iff_subset]
    exact hs
  rw [h.graph.entropyAt_indep_of_basepoint n 1 x,VTGraph.entropyAt,
    ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite he]
  unfold entropy
  rw [←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MeasureTheory.Measure.real,PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  unfold prob Real.negMulLog
  ring

/-- The particular entropy gain needed to test the covariance of a long
walk. It is the information in its first letter about the endpoint. -/
theorem first_letter_time {x d : ℝ} (hx : 40 ≤ x) (hd : 1 ≤ d)
    (hb : log ((ball S (exp x)).card:ℝ) ≤ d*x) :
    ∃ k : ℕ, exp (3/5*x) < (k:ℝ)+1 ∧ (k:ℝ)+1 ≤ exp (13/20*x) ∧
      ((k:ℝ)+1) * (entropy (ball S (exp x)) (h.prob (k+1) 1) -
        ∑ t ∈ S, uniform S t * entropy (ball S (exp x)) (h.prob k t)) ≤ 40*d := by
  let : MeasurableSpace G := ⊤
  let : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  obtain ⟨k,ha,hb',hc⟩ := h.cayley_good_time hx hd hb
  refine ⟨k,ha,hb',?_⟩
  have hi : (k:ℝ)+1 ≤ exp x := hb'.trans (Real.exp_le_exp.mpr (by linarith))
  have hg : (h.graph.walkPMF (k+1) 1).support ⊆ (ball S (exp x) : Set G) :=
    fun _ hy => ball_mono hi (by rw [←Nat.cast_succ]; exact h.walk_support_one _ hy)
  have he : ∀ t ∈ S, entropy (ball S (exp x)) (h.prob k t) = h.graph.entropyAt k 1 := by
    intro t ht
    exact h.walk_entropy (h.walk_support zero_le_one (subset_ball le_rfl ht) (by linarith))
  rw [h.walk_entropy hg,Finset.sum_congr rfl (fun t ht => congrArg (uniform S t * ·) (he t ht)),
    ←Finset.sum_mul,h.law_uniform.mass,one_mul]
  exact hc

end Marking

end Vtlean.NonVN
