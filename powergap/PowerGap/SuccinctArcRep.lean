/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.PlanePolar
public import PowerGap.SuccinctBulkCycle
public import PowerGap.SuccinctCoreTrace
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctJointCluster
public import PowerGap.SuccinctPlaneCommon
public import PowerGap.SuccinctSphericalCode

/-! Two nearby phases give nearby values of the truncated sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem compare_power (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) (i : ℕ) :
    ‖z^i-w^i‖ ≤ (i:ℝ)*‖z-w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z^(i+1)-w^(i+1) = (z^i-w^i)*z+w^i*(z-w) by rw [pow_succ,pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) a).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b))

theorem compare_lens (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) (l : m ≤ N) :
    |lens m z - lens m w| ≤ (N:ℝ)^2*‖z-w‖ := by
  rw [lens,lens,add_sub_add_left_eq_sub,← Complex.sub_re,← sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have q (j : ℕ) (hj : j ∈ range m) : ‖z^(j+1)-w^(j+1)‖ ≤ (N:ℝ)*‖z-w‖ :=
    (compare_power a b _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_trans (mem_range.mp hj : j+1 ≤ m) l)) (norm_nonneg _))
  refine (sum_le_sum q).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)

theorem lens_close {c : ℂ} (a : ‖z‖ = 1) (b : ‖w‖ = 1)
    (f : ‖c‖ ≤ 1) (l : m ≤ N) (near : (N:ℝ)^2*‖z-w‖ ≤ ε) :
    lens m (z*c) ≤ lens m (w*c) + ε := by
  have h := compare_lens (z := z*c) (w := w*c)
    (by rw [norm_mul,a,one_mul];exact f) (by rw [norm_mul,b,one_mul];exact f) l
  rw [← sub_mul,norm_mul] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) f)
      (sq_nonneg _)).trans near)))

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! Nonnegativity survives truncation on the chosen circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem sum_positive (p : 0 < m) (q : ‖z‖ ≤ 1) (small : (m:ℝ)*‖z‖^m ≤ 1/8) :
    0 ≤ 1 + (∑ j ∈ range m, z^(j+1)).re := by
  let a := ∑ j ∈ range m, z^(j+1)
  have x : ‖a‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum fun j (_ : j ∈ range m) =>
      show ‖z^(j+1)‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) q)
  have z₀ : z*(1+a)-a = z^(m+1) := by
    have f : a = z*∑ j ∈ range m, z^j := by simp only [a,pow_succ',mul_sum]
    rw [f,show z*(1+z*∑ j ∈ range m, z^j)-(z*∑ j ∈ range m, z^j) =
      z*(1+(∑ j ∈ range m, z^j)*(z-1)) by ring, geom_sum_mul,add_sub_cancel,pow_succ']
  have e := norm_sub_norm_le a (z*(1+a))
  rw [norm_sub_rev,z₀,norm_pow,norm_mul] at e
  have y : ‖a‖-‖1+a‖ ≤ ‖z‖^m :=
    (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) q) ‖a‖).trans
      (e.trans (pow_le_pow_of_le_one (norm_nonneg _) q (by omega)))
  have b : ‖a‖+‖1+a‖ ≤ 3*(m:ℝ) := by
    have f := norm_add_le (1:ℂ) a
    rw [norm_one] at f
    linarith only [f,x,show 1 ≤ (m:ℝ) by exact_mod_cast p]
  have h := mul_le_mul y b (by positivity) (by positivity)
  have g : ‖1+a‖^2 = 1+2*a.re+‖a‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  change 0 ≤ 1 + a.re
  linarith only [g,h,small]

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! Charging a spectral concentration to a sum of positive parts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} {A : Finset I} {f : I → ℝ} {D F x : ℝ}

theorem square_charge (c : 0 ≤ D) (p : 0 ≤ x) (pos : ∀ i ∈ A, 0 ≤ f i)
    (up : ∀ i ∈ A, f i ≤ N) (dom : ∑ i ∈ A, f i ≤ F)
    (small : F ≤ 16*D → ∀ i ∈ A, f i ≤ (K:ℝ)/16)
    (big : 16*D < F → F ≤ 16*D*x) :
    ∑ i ∈ A, (f i)^2 ≤ ((K:ℝ)/16)*∑ i ∈ A, f i + 16*N*D*x := by
  rcases le_or_gt F (16*D) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (small h i hi) (pos i hi)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sum_nonneg pos))
  have q : ∑ i ∈ A, (f i)^2 ≤ (N:ℝ)*∑ i ∈ A, f i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (up i hi) (pos i hi)
  exact (q.trans (mul_le_mul_of_nonneg_left (dom.trans (big h)) (by positivity))).trans_eq (by ring)

theorem many_large {w : I → ℕ → ℝ} {H : ℕ → ℝ}
    (np : 0 < N)
    (mass : ∀ i ∈ A, ∑ k ∈ range N, w i k = N)
    (energy : ∀ i ∈ A, (N:ℝ)*K ≤ 8 * ∑ k ∈ range N, w i k ^ 2)
    (cost : ∀ k ∈ range N, ∑ i ∈ A, w i k ^ 2 ≤
      ((K:ℝ)/16)*∑ i ∈ A, w i k + 16*N*D*H k) :
    (A.card:ℝ)*K ≤ 256*D*∑ k ∈ range N, H k := by
  have a := sum_le_sum cost
  have b := sum_le_sum energy
  have c : ∑ i ∈ A, ∑ k ∈ range N, w i k = A.card*(N:ℝ) := by
    rw [sum_congr rfl mass,sum_const,nsmul_eq_mul]
  rw [sum_add_distrib, ← mul_sum,← mul_sum,sum_comm,sum_comm (s := range N) (t := A),c] at a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at b
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  linarith only [b,a]

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! A dense cluster can carry significant weight only where the combined density is large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} [Fintype I] {D : ℝ} {g : ℕ → ℂ} {Y : I → ℂ}
  {r L : ℕ} {b : I → Finset I}

theorem piece_small {f : I → ℝ} {i : I} (p : 0 ≤ D)
    (fee : 1024*D < (r:ℝ)*K)
    (h : r ≤ (b i).card)
    (nn : ∀ j, 0 ≤ f j)
    (x : ∑ j, f j ≤ 16*D)
    (cl : ∀ j ∈ b i, f i ≤ f j + (K:ℝ)/32) :
    f i ≤ (K:ℝ)/16 := by
  have q (j : I) (hj : j ∈ b i) : f i - (K:ℝ)/32 ≤ f j :=
    sub_le_iff_le_add.mpr (cl j hj)
  have u := (sum_le_sum q).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => nn j)).trans x)
  rw [sum_const,nsmul_eq_mul] at u
  have z : 1024*D < ((b i).card:ℝ)*K :=
    fee.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  have pos : 0 < ((b i).card:ℝ) :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) z) (by positivity)
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,z,p]

omit [Fintype I] in
theorem near_weight (a : Grid N g) (np : m < N)
    (u : ∀ i, ‖Y i‖ = 1) (e : 0 ≤ ρ) (j : ρ ≤ 1)
    (cl : ∀ i, ∀ h ∈ b i, (N:ℝ)^2 * ‖Y i-Y h‖ ≤ (K:ℝ)/32)
    (k : ℕ) (i : I) (h : I) (w : h ∈ b i) :
    lens m (Y i*ρ*g k) ≤ lens m (Y h*ρ*g k) + (K:ℝ)/32 := by
  simp only [mul_assoc]
  exact lens_close (u i) (u h) (by rw [norm_mul,a.unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg e]; exact j) np.le (cl i h w)

theorem Grid.density (a : Grid N g) (mp : 0 < m) (np : m < N)
    (unit : ‖z‖ = 1) (e : 0 ≤ ρ) (j : ρ ≤ 1) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (k : ℕ) : 0 ≤ lens m (z*ρ*g k) ∧ lens m (z*ρ*g k) ≤ N := by
  have eq : ‖z*ρ*g k‖ = ρ := by
    rw [norm_mul,a.unit,mul_one,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
  exact ⟨sum_positive mp (eq.le.trans j) (by rw [eq]; exact
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr np.le) (by positivity)).trans tiny),
    lens_upper np (eq.le.trans j)⟩

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! A bound for the total number of labels with too many neighbors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch.Bulk
open BGT.Gap.Power.Rotations.Sketch
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} [Fintype I] {D : ℝ} {g : ℕ → ℂ} {Y : I → ℂ}
  {r L : ℕ} {b : I → Finset I} {H : ℕ → ℝ}

theorem scatter (a : Grid N g) (np : m+m < N) (kp : 0 < K) (fit : K ≤ m)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (half : 1/2 ≤ ρ^K) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (p : 0 ≤ D) (unit : ∀ i, ‖Y i‖ = 1)
    (cl : ∀ i, ∀ h ∈ b i, (N:ℝ)^2 * ‖Y i-Y h‖ ≤ (K:ℝ)/32)
    (cost : 1024*D < (r:ℝ)*K)
    (loss : 1024*D*(∑ k ∈ range N, H k) < (L:ℝ)*K)
    (pos : ∀ k, 0 ≤ H k)
    (mass : ∀ k ∈ range N,
      ∑ i, lens m (Y i*ρ*g k) ≤ 8*D+4*D*H k)
    (A : Finset I) (large : L ≤ 4*A.card) :
    ∃ i ∈ A, (b i).card ≤ r := by
  by_contra! bad
  have mn : m < N := by omega
  have nn : 0 < N := by omega
  let f (i : I) (k : ℕ) := lens m (Y i*ρ*g k)
  have val (i : I) (k : ℕ) : 0 ≤ f i k ∧ f i k ≤ N :=
    Grid.density a (by omega) mn (unit i) e j tiny k
  have paid (k : ℕ) (hk : k ∈ range N) :
      ∑ i ∈ A, f i k ^ 2 ≤ ((K:ℝ)/16)*∑ i ∈ A, f i k + 16*N*D*H k := by
    have dom : ∑ i ∈ A, f i k ≤ ∑ i, f i k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (val i k).1)
    refine square_charge p (pos k) (fun i _ => (val i k).1) (fun i _ => (val i k).2) dom ?_ ?_
    · exact fun h i hi => piece_small (b := b) (i := i) (f := fun z => f z k) p cost (bad i hi).le (fun z => (val z k).1) h
        (near_weight a mn unit e j cl k i)
    intro h
    have d : ∑ i, f i k ≤ 8*D+4*D*H k := mass k hk
    linarith only [d,h,p]
  have q (i : I) (_ : i ∈ A) : (N:ℝ)*K ≤ 8*∑ k ∈ range N, f i k ^ 2 := by
    have hw : ‖Y i*ρ‖ = ρ := by
      rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
    exact Grid.lower a np fit (hw.le.trans j) (by rw [hw]; exact half)
  have v := many_large nn (fun i (_ : i ∈ A) => Grid.mass a mn (Y i*ρ)) q paid
  have l : (L:ℝ) ≤ 4*A.card := by exact_mod_cast large
  linarith only [loss,v,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) K)]

end BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk
end

/-! The positive half of the paired sum on the first subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ} {N : ℕ}

theorem upper_mass [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (mp : 0 < m) (mn : m < N) (e : 0 ≤ ρ) (j : ρ ≤ 1) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (cost : (m:ℝ)^2*ε ≤ 1) (k : ℕ) :
    (∑ i, Bulk.lens m (phase (angleValues Y₀ i) * ρ * Disc.phase N k)) ≤
      8*dR E + 4*dR E*Bulk.excess (Disc.signal m U (ρ*Disc.phase N k)) := by
  have g := Bulk.cycle_grid (mp.trans mn)
  have y : ‖(ρ:ℂ)*Disc.phase N k‖ ≤ 1 := by
    rw [norm_mul,g.unit,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    exact j
  refine le_trans ?_ (paired_mass a b p y cost)
  simp only [← mul_assoc]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i _ =>
    (BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk.Grid.density g mp mn (doubled_unit Y₁ i) e j tiny k).1))
  exact overlap_rows univ (fun i => Bulk.lens m (doubled Y₀ i * ρ * Disc.phase N k))
    (fun i => (BGT.Gap.Power.Rotations.Succinct.Sketch.Bulk.Grid.density g mp mn (doubled_unit Y₀ i) e j tiny k).1)

theorem width_fit {s t w : ℝ} {D : ℕ} (l : |s| ≤ 1) (r : |t| ≤ 1)
    (f : 4096*(N:ℝ)^4*w ≤ (D:ℝ)^2) (cl : |s-t| ≤ w) :
    (N:ℝ)^2 * ‖phase s - phase t‖ ≤ (D:ℝ)/32 := by
  have k := mul_le_mul_of_nonneg_left ((phase_distance l r).trans
    (mul_le_mul_of_nonneg_left cl (by norm_num))) (show 0 ≤ (N:ℝ)^4 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [k,f]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Simultaneous bounds for typical multiplicity and for the size of the exceptional set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ} {N D L M : ℕ} {w : ℝ}

theorem strong_scattered [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (light : Disc.Strong N M L U) (mp : 0 < M)
    (cost : (N:ℝ)^2*ε ≤ 1) (width : 4096*(N:ℝ)^4*w ≤ (M:ℝ)^2)
    (cover : 1024*finrank ℝ E < r*M)
    (lost : 1024*finrank ℝ E*L < D*M) :
    Scattered (angleValues Y₀) w D r := by
  obtain ⟨_,m,fit,extra,ρ,e,j,half,tiny,g⟩ := light
  have np : 0 < N := by omega
  have z : (m:ℝ)^2*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (by omega : m ≤ N)) _) p).trans cost
  have c : 1024*dR E < (r:ℝ)*M := by unfold dR; exact_mod_cast cover
  have f : 1024*dR E*L < (D:ℝ)*M := by unfold dR; exact_mod_cast lost
  intro A large
  exact Bulk.scatter (b := around (angleValues Y₀) w)
    (Y := fun i => phase (angleValues Y₀ i)) (Bulk.cycle_grid np) extra mp fit e j half tiny
    (dR_nonneg _) (fun i => phase_unit (angleValues_unit Y₀ i))
    (fun _ _ h => width_fit (angleValues_unit _ _) (angleValues_unit _ _) width (mem_filter.mp h).2)
    c (lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) (dR_nonneg _))) f)
    (fun _ => Bulk.excess_nonneg _) (fun k _ => upper_mass a b p (mp.trans_le fit) (by omega)
      e j tiny z k) A large

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The complementary polar correction and two independent dimension bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {t D κ L₀ i M : ℕ}

theorem other_polar (h : commError P.starProjection U ≤ ε) (q : ε < 1) :
    ∃ V : Rot Pᗮ, Shadows Pᗮ.subtypeₗᵢ U V (4*ε) := by
  have p := (commError_nonneg _ _).trans h
  have r : commError Pᗮ.starProjection U ≤ ε := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      commError,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,norm_sub_rev]
    exact h
  obtain ⟨V,a⟩ := plane_polar r q
  exact ⟨V,shadows_relax a (by linarith only [p])⟩

theorem scales (big : 6000001 ≤ t) (bound : L₀ ≤ 1200000) (high : 3 ≤ κ) :
    power t (L₀+6)^2 * (4*(tower t κ)⁻¹) ≤ 1 ∧
      4096*power t (L₀+6)^4 * invPower t 2600000 ≤ power t L₀ ^ 2 := by
  constructor
  · rw [← mul_assoc,mul_comm _ (4:ℝ),power_pow,← div_eq_mul_inv,
      div_le_iff₀ (by unfold tower; positivity : 0 < tower t κ),one_mul]
    exact (power_gain big (by omega : (L₀+6)*2 < 3000000) (by norm_num)).trans
      (polynomial_le_tower big (by decide) _ high)
  rw [power_pow,power_pow,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),power_mul]
  exact power_gain big (by omega) (by norm_num)

theorem sizes {L₂ : ℕ} (big : 6000001 ≤ t) (ceil : D ≤ t^(i+1))
    (j : r+3 ≤ L₀) (g : M+L₂+3 ≤ L₀) :
    1024*D < t^(i-r)*t^L₀ ∧
      1024*D*t^L₂ < t^(i-M)*t^L₀ := by
  have h := Nat.mul_le_mul (by omega : 1024 ≤ t) ceil
  rw [← pow_succ'] at h
  constructor
  · refine h.trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  refine (Nat.mul_le_mul_right _ h).trans_lt ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The number of neighbours and the exceptional dimension can be chosen independently. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {t κ L₀ i M : ℕ}

/-- The exponent saved in the local multiplicity can approach the whole moment
range. Independently, the exponent saved in the exceptional dimension is
controlled by the actual excess bound in high dimension. -/
theorem independent_scattering [Nontrivial E] (big : 6000001 ≤ t)
    (bound : L₀ ≤ 1200000) (high : 3 ≤ κ) (ceil : finrank ℝ E ≤ t^(i+1))
    (first : r+3 ≤ L₀) (second : M+Disc.excessDegree t (finrank ℝ E) L₀+3 ≤ L₀)
    (h : commError P.starProjection U ≤ (tower t κ)⁻¹)
    (q : (tower t κ)⁻¹ < 1)
    (a : Shadows P.subtypeₗᵢ U Y₀ (4*(tower t κ)⁻¹))
    (light : Disc.AtLevel t L₀ U) :
    Scattered (angleValues Y₀) (invPower t 2600000) (t^(i-M)) (t^(i-r)) := by
  obtain ⟨V,b⟩ := other_polar h q
  obtain ⟨s,c⟩ := scales big bound high
  obtain ⟨y,z⟩ := sizes big ceil first second
  exact strong_scattered a b (by unfold tower; positivity) light
    (pow_pos (by omega) _) s c y z

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A phase label per point, with a common estimate on equal-label pairs in the same coarse cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem ArcControl.labels [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i)) :
    ∃ f : I → ℕ, (S.image f).card ≤ 2^((l+3)*2) ∧ ∀ i ∈ S, ∀ j ∈ S, f i = f j →
      NearOn ((R i)⁻¹ * R j) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  have e (i : I) : ∃ z : ℂ, i ∈ S → ‖z‖ = 1 ∧
      NearOn (R i) (scaleMatrix J z) r ((2:ℝ)^l)⁻¹ := by
    by_cases hi : i ∈ S
    · obtain ⟨u,s,c⟩ := g.phase (a i hi) (w i hi)
      exact ⟨u,fun _ => ⟨s,c⟩⟩
    exact ⟨0,fun p => (hi p).elim⟩
  choose z h using e
  have b := unit_family_cost S z (fun i hi => (h i hi).1.le) l
  rw [Complex.finrank_real_complex] at b
  obtain ⟨f,num,col⟩ := realization S z ((2:ℝ)^l)⁻¹
  refine ⟨f,num.trans b,fun i hi j hj hj' => ?_⟩
  exact (h i hi).2.translate (h j hj).2 g.scalar (close_in_cell g.nonneg col i hi j hj hj')

theorem ArcControl.clique [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ < separation (R i) (R j)) :
    S.card ≤ 2^((l+3)*2) := by
  obtain ⟨f,b,h⟩ := g.labels a w
  have inj : Set.InjOn f S := fun i hi j hj e =>
    Classical.byContradiction fun v => (sep i hi j hj v).not_ge (g.near (h i hi j hj e))
  rwa [card_image_of_injOn inj] at b

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Power differences factor into translated copies of a single aligned difference. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


omit [Nontrivial E] in
theorem phase_word (p : NearOn (U⁻¹*V) 1 r η)
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    (U^k)⁻¹ * V^k ∈ (C.filter (fun W => NearOn W 1 r η))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (filter _ C)]
    have a : (U^k)⁻¹*(U⁻¹*V)*U^k ∈ C.filter (fun W => NearOn W 1 r η) :=
      mem_filter.mpr ⟨s k (by omega),p.pull (U^k)⟩
    have b := mul_mem_mul a (ih (fun j hj => s _ (by omega)))
    rw [show ((U^k)⁻¹*(U⁻¹*V)*U^k)*((U^k)⁻¹*V^k) = (U^(k+1))⁻¹*V^(k+1) by
      rw [pow_succ' U,pow_succ' V];group] at b
    exact b

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem CoreBudget.long (z : CoreBudget E ε η δ H m r) (p : δ ≤ 1) :
    finrank ℝ E ≤ m := by
  have a : (finrank ℝ E:ℝ) ≤ m := by
    have v := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (pow_le_one₀ z.tol p (n := 2))
    linarith only [z.many,v,Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  exact_mod_cast a

theorem ArcControl.powers (g : ArcControl E C J K r η δ ρ)
    (small : δ ≤ 1) (km : k ≤ finrank ℝ E)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (s : ∀ j < k, (U^j)⁻¹ * (U⁻¹*V) * U^j ∈ C) :
    separation (U^k) (V^k) ≤ ρ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  have lim := km.trans (z.long small)
  have e := ((p.subset (show B ⊆ C from filter_subset _ _)).words g.scalar b z.powers
    z.nn z.tiny z.few z.scale z.room z.dim w lim (phase_word a s)).2
  have nn := z.scale
  apply e.frame_close (by positivity) g.scale
  have le : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
    refine le_trans ?_ z.walk
    gcongr
  have h := g.fit
  unfold dR at *
  rw [Nat.cast_add] at h
  linarith only [le,h,Nat.cast_nonneg (α := ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (sq_nonneg (3*η))]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Uniform power distances control the adjoint average without multiplying by the number of terms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {L : ℕ}

omit [FiniteDimensional ℝ E] in
theorem turn_power (U V : Rot E) (k : ℕ) : (turn V U)^k = turn (V^k) U := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,turn,turn,turn]
    group

omit [FiniteDimensional ℝ E] in
theorem motion_flat (l : 0 < L) (h : ∀ k < L, ‖(U^k) x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ δ := by
  have lp : (0:ℝ) < L := by positivity
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (s := range L) (fun i hi => h i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

theorem motion_conjugate (p : 0 < L)
    (h : ∀ k < L, separation ((turn W U)^k) ((turn W V)^k) ≤ δ) :
    ‖adAverage W L (point (U⁻¹*V))-point (U⁻¹*V)‖ ≤ δ := by
  unfold adAverage adSum
  simp only [map_pow adRot]
  refine motion_flat p (fun k hk => ?_)
  rw [← map_pow adRot,turn_relative,← turn_power,← turn_power]
  exact h k hk

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One representative per cluster of scalar multiples at the coarse scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {a₀ b₀ c₀ : Finset (Rot E)}

structure Mesh (J : E →L[ℝ] E) (A B : Finset (Rot E)) : Prop where
  subset : B ⊆ A
  low : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → bias J (U⁻¹*V) < 1/50
  covers : ∀ U ∈ A, ∃ V ∈ B, 1/50 ≤ bias J (V⁻¹*U)

variable [Nontrivial E]

theorem mesh_exists (s : ScalarList J K) (a₀ : Finset (Rot E)) :
    ∃ b₀, Mesh J a₀ b₀ := by
  have sym (U V : Rot E) : bias J (U⁻¹*V) = bias J (V⁻¹*U) := by
    rw [← bias_reverse s,mul_inv_rev,inv_inv]
  have refl (U : Rot E) (_ : U ∈ a₀) : 1/50 ≤ bias J (U⁻¹*U) := by
    simp only [inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  obtain ⟨a,u,w,f⟩ := score_net a₀ (fun U V => bias J (U⁻¹*V)) _ sym refl
  exact ⟨a,u,w,f⟩

omit [Nontrivial E] in
theorem Mesh.nonempty (p : Mesh J a₀ b₀) (h : a₀.Nonempty) : b₀.Nonempty := by
  obtain ⟨x,w⟩ := h
  obtain ⟨y,v,_⟩ := p.covers x w
  exact ⟨y,v⟩

theorem Mesh.apart (p : Mesh J a₀ b₀) : Apart b₀ 1 := by
  intro U u V v n
  by_contra! d
  have k := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at k
  linarith only [k,real_le_bias J (U⁻¹*V),p.low U u V v n]

omit [Nontrivial E] in
theorem Mesh.assign (p : Mesh J a₀ b₀) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a₀, f U ∈ b₀ ∧ 1/100 < bias J ((f U)⁻¹*U) := by
  have w (U : Rot E) : ∃ V, U ∈ a₀ → V ∈ b₀ ∧ 1/100 < bias J (V⁻¹*U) := by
    by_cases u : U ∈ a₀
    · obtain ⟨V,v,g⟩ := p.covers U u
      exact ⟨V,fun _ => ⟨v,(by norm_num : (1:ℝ)/100 < 1/50).trans_le g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Choosing one point of a finite set per occurring pair of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {L : Type} [DecidableEq L]

theorem label_reps {I : Type} [DecidableEq I] [Nonempty I]
    {s : Finset I} (f : I → L) :
    ∃ c ⊆ s, c.card ≤ (s.image f).card ∧ ∀ x ∈ s, ∃ y ∈ c, f y = f x := by
  have u (z : L) : ∃ y : I, z ∈ s.image f → y ∈ s ∧ f y = z := by
    by_cases p : z ∈ s.image f
    · obtain ⟨y,v,h⟩ := mem_image.mp p
      exact ⟨y,fun _ => ⟨v,h⟩⟩
    exact ⟨Classical.arbitrary I,fun w => (p w).elim⟩
  choose g a using u
  refine ⟨(s.image f).image g,?_,card_image_le,fun x hx => ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (a z hz).1
  have e := mem_image_of_mem f hx
  exact ⟨g (f x),mem_image_of_mem g e,(a (f x) e).2⟩

theorem paired_reps {T : Type} [DecidableEq T]
    {s : Finset T} {a₀ : Finset L} (f : T → L) (g : s → ℕ)
    (u : ∀ i ∈ s, f i ∈ a₀) (v : (univ.image g).card ≤ n) :
    ∃ c ⊆ s, c.card ≤ n*a₀.card ∧
      ∀ x : s, ∃ y : s, y.val ∈ c ∧ f y.val = f x.val ∧ g y = g x := by
  by_cases h : Nonempty s
  · let k := fun x : s => (g x,f x.val)
    obtain ⟨b,_,z,j⟩ := label_reps (s := univ) k
    have t : univ.image k ⊆ (univ.image g) ×ˢ a₀ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem g hx,u x.val x.property⟩
    have r := (card_le_card t).trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ v))
    refine ⟨b.image Subtype.val,?_,card_image_le.trans (z.trans r),fun x => ?_⟩
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property
    obtain ⟨y,hy,p⟩ := j x (mem_univ _)
    exact ⟨y,mem_image_of_mem _ hy,congrArg Prod.snd p,congrArg Prod.fst p⟩
  exact ⟨∅,empty_subset _,by simp,fun x => (h ⟨x⟩).elim⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
