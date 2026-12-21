/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCircleKernel
public import PowerGap.ShorterKernelInverse
public import PowerGap.ShorterPulseCommutator

/-! A single polynomial detects all short orders on tuples, including approximate roots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} [Fintype C] {M m H : ℕ} {b : ℝ}

def interpolateAt (M m : ℕ) {S : Finset (C → ℂ)} (c : S → ℂ) (x : C → ℂ) : ℂ :=
  ∑ z : S, c z * kernel (128*M) m z.val x

structure Interpolator (M m H : ℕ) (b : ℝ) (C : Type) [Fintype C] where
  S : Finset (C → ℂ)
  c : S → ℂ
  mass : (∑ z, ‖c z‖) ≤ b
  centers : Centers H M S
  length : 0 < M
  one : interpolateAt M m c 1 = 1
  vanish : ∀ r, 2 ≤ r → r ≤ M → ∀ x, Good H r x →
    ∃ y ∈ S, interpolateAt M m c y = 0 ∧ ∀ i, ‖x i-y i‖ ≤ 32/H

theorem interpolator_exists (C : Type) [Fintype C] (h : 128 ≤ H) (p : 0 < M)
    (bp : 0 < b) (small : b * (binCount M (Fintype.card C) * (1/2:ℝ)^m) ≤ b-1) :
    Nonempty (Interpolator M m H b C) := by
  obtain ⟨S,v,cover⟩ := get_centers C h p
  let K := fun i j : S => kernel (128*M) m i.val j.val
  have diag (i : S) : K i i = 1 :=
    kernel_one (by positivity) (v.unit _ i.property) _
  have off (i j : S) (ne : i ≠ j) : ‖K i j‖ ≤ (1/2:ℝ)^m :=
    kernel_small p (v.unit _ i.property) (v.unit _ j.property)
      (v.apart j.property i.property (fun e => ne (Subtype.ext e.symm))) m
  let a : S := ⟨1,v.one⟩
  have cap : b * (Fintype.card S * (1/2:ℝ)^m) ≤ b-1 := by
    rw [Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr v.bound) (by positivity)) bp.le).trans small
  obtain ⟨c,mass,test⟩ := interpolate diag off (by positivity) a bp cap
  refine ⟨⟨S,c,mass,v,p,?_,?_⟩⟩
  · exact (test a).trans (ite_eq_left rfl)
  intro r lo hi x gx
  obtain ⟨y,hy,ne,g⟩ := cover r lo hi x gx
  refine ⟨y,hy,?_,g⟩
  exact (test ⟨y,hy⟩).trans (ite_eq_right (fun e => ne (congrArg Subtype.val e)))

namespace Interpolator

variable (f : Interpolator M m H b C)

def eval (x : C → ℂ) := interpolateAt M m f.c x

theorem exact_one : f.eval 1 = 1 := f.one

theorem bound (x : C → ℂ) (unit : ∀ i, ‖x i‖ = 1) : ‖f.eval x‖ ≤ b := by
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans f.mass)
  intro z _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bound lp
    (f.centers.unit _ z.property) unit m)

theorem close {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M) {x : C → ℂ} (g : Good H r x) :
    ‖f.eval x‖ ≤ b * (m * (Fintype.card C * (((128*M:ℕ):ℝ)*(32/H)))) := by
  obtain ⟨y,hy,e,d⟩ := f.vanish r lo hi x g
  have lp : 0 < 128*M := Nat.mul_pos (by decide) f.length
  change ‖interpolateAt M m f.c x‖ ≤ _
  rw [← sub_zero (interpolateAt M m f.c x),← e,interpolateAt,interpolateAt,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f.mass (by positivity))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro z _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_lip lp (f.centers.unit _ z.property)
    g.unit (f.centers.unit _ hy) d m) (norm_nonneg _)

end Interpolator

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The small excess in the coefficient sum costs at most a factor two in the complete product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H : ℕ}

def excess (N : ℕ) : ℝ := 1 / (16*N)
def weight (N : ℕ) : ℝ := 1 + excess N

theorem excess_nonneg (N : ℕ) : 0 ≤ excess N := by unfold excess; positivity
theorem weight_one (N : ℕ) : 1 ≤ weight N := le_add_of_nonneg_right (excess_nonneg _)
theorem weight_pos (N : ℕ) : 0 < weight N := lt_of_lt_of_le zero_lt_one (weight_one _)

theorem excess_le (p : 0 < N) : excess N ≤ 1 := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast p
  rw [excess,div_le_iff₀ (by positivity)]
  linarith only [n]

theorem weight_le (p : 0 < N) : weight N ≤ 2 := by
  unfold weight
  linarith only [excess_le p]

theorem weight_power (p : 0 < N) : (weight N)^(8*N) ≤ 2 := by
  have e := one_add_mul_le_pow (show -2 ≤ -excess N by linarith only [excess_le p]) (8*N)
  have v : 1+((8*N:ℕ):ℝ)* -excess N = 1/2 := by
    rw [excess]
    push_cast
    field_simp
    ring
  rw [v] at e
  have b : weight N * (1 + -excess N) ≤ 1 := by
    unfold weight
    nlinarith only [sq_nonneg (excess N)]
  have h := pow_le_one₀ (mul_nonneg (weight_pos N).le (by linarith only [excess_le p]))
    b (n := 8*N)
  rw [mul_pow] at h
  linarith only [(mul_le_mul_of_nonneg_left e (pow_nonneg (weight_pos N).le (8*N))).trans h]

theorem price_fits {K : ℕ} (p : 0 < N) (room : 32*N*K ≤ 2^m) :
    weight N * (K * (1/2:ℝ)^m) ≤ weight N - 1 := by
  have e : 32 * (N:ℝ) * K ≤ 2^m := by exact_mod_cast room
  refine (mul_le_mul_of_nonneg_right (weight_le p) (by positivity : (0:ℝ) ≤ K*(1/2:ℝ)^m)).trans ?_
  rw [weight,add_sub_cancel_left,excess,div_pow,one_pow]
  field_simp
  linarith only [e]

theorem weighted_interpolator (C : Type) [Fintype C] (h : 128 ≤ H) (p : 0 < M)
    (np : 0 < N) (room : 32*N*binCount M (Fintype.card C) ≤ 2^m) :
    Nonempty (Interpolator M m H (weight N) C) :=
  interpolator_exists C h p (weight_pos _) (price_fits np room)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Leave room for rounding the list before testing all its powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B]

theorem robust_real_part (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2) :
    Fintype.card B ≤ 32 * (univ.filter fun i => 3/16 ≤ f i).card := by
  have pt (i : B) : (f i)^2 + f i ≤ 1/4 + if 3/16 ≤ f i then 2 else 0 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (unit i)
    split_ifs with h
    · nlinarith
    nlinarith
  have e := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite,sum_const_zero,add_zero,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at e
  suffices (Fintype.card B : ℝ) ≤ 32 * (univ.filter fun i => 3/16 ≤ f i).card by
    exact_mod_cast this
  linarith only [e,big,(abs_le.mp small).1, Nat.cast_nonneg (α := ℝ) (Fintype.card B)]

theorem robust_real_parts (z : B → ℂ) (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2)
    (lip : ∀ i j, f i - f j ≤ ‖z i - z j‖) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 3/8 ≤ ‖z i - z j‖ := by
  refine ⟨fun q => if q then univ.filter (fun i => 3/16 ≤ f i)
    else univ.filter (fun i => 3/16 ≤ -f i),?_,?_⟩
  · rintro (_|_)
    · exact robust_real_part (fun i => -f i) (by simpa using unit) (by simpa using small) (by simpa using big)
    exact robust_real_part f unit small big
  intro i hi j hj
  simp at hi hj
  linarith only [hi,hj,lip i j]

theorem robust_circle_parts (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (small : ‖∑ i, z i‖ ≤ Fintype.card B / (100:ℝ)) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 3/8 ≤ ‖z i - z j‖ := by
  have e : (∑ i, (z i).re^2) + (∑ i, (z i).im^2) = Fintype.card B := by
    rw [← sum_add_distrib]
    have pt (i : B) : (z i).re^2 + (z i).im^2 = 1 := by
      rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,unit,one_pow]
    simp [pt]
  by_cases h : (Fintype.card B : ℝ)/2 ≤ ∑ i, (z i).re^2
  · refine robust_real_parts z (fun i => (z i).re)
      (fun i => (Complex.abs_re_le_norm _).trans (unit i).le) ?_ h ?_
    · rw [← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans small
    intro i j
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine robust_real_parts z (fun i => (z i).im)
    (fun i => (Complex.abs_im_le_norm _).trans (unit i).le) ?_ (by linarith) ?_
  · rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans small
  intro i j
  rw [← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! For each list of bins choose two test sets per power, shared by every list in those bins. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

abbrev Stamp (M : ℕ) := Fin (256*M+1) × Fin (256*M+1)

variable {B : Type} {M : ℕ}

def phaseStamp (M : ℕ) (z : B → ℂ) (h : ∀ i, ‖z i‖ = 1) : B → Stamp M := fun i =>
  (⟨_,bin_small ((Complex.abs_re_le_norm _).trans (h i).le) M⟩,
    ⟨_,bin_small ((Complex.abs_im_le_norm _).trans (h i).le) M⟩)

theorem stamp_close {z w : B → ℂ} {p : ∀ i, ‖z i‖ = 1} {q : ∀ i, ‖w i‖ = 1}
    (eq : phaseStamp M z p = phaseStamp M w q) (i : B) (j : Fin M) :
    ‖(z i)^(j.val+1)-(w i)^(j.val+1)‖ ≤ 1/32 := by
  have e := congrFun eq i
  have h := encode_close (M := M) (p i) (q i)
    (congrArg (fun a => a.1.val) e) (congrArg (fun a => a.2.val) e)
  refine (powers_lip (p i).le (q i).le _).trans ?_
  have x : (↑(j.val+1:ℕ):ℝ) ≤ M := by exact_mod_cast j.isLt
  linarith only [h,mul_le_mul_of_nonneg_right x (norm_nonneg (z i-w i))]

variable [Fintype B]

theorem stamp_sets (s : B → Stamp M) (j : Fin M) :
    ∃ a : Bool → Finset B, (∀ r, Fintype.card B ≤ 32*(a r).card) ∧
      ∀ (z : B → ℂ) (p : ∀ i, ‖z i‖ = 1), phaseStamp M z p = s →
        ‖∑ i, (z i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ) →
        ∀ i ∈ a true, ∀ k ∈ a false, 1/4 ≤ ‖(z i)^(j.val+1)-(z k)^(j.val+1)‖ := by
  by_cases h : ∃ (w : B → ℂ) (q : ∀ i, ‖w i‖ = 1), phaseStamp M w q = s ∧
      ‖∑ i, (w i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ)
  · obtain ⟨w,q,eq,low⟩ := h
    obtain ⟨a,g,f⟩ := robust_circle_parts (fun i => (w i)^(j.val+1))
      (by intro i; rw [norm_pow,q,one_pow]) low
    refine ⟨a,g,?_⟩
    intro z p e _ i hi k hk
    have u := stamp_close (eq.trans e.symm) i j
    have v := stamp_close (e.trans eq.symm) k j
    have a₁ := f i hi k hk
    have a₂ := norm_sub_le_norm_sub_add_norm_sub ((w i)^(j.val+1)) ((z i)^(j.val+1)) ((w k)^(j.val+1))
    have a₃ := norm_sub_le_norm_sub_add_norm_sub ((z i)^(j.val+1)) ((z k)^(j.val+1)) ((w k)^(j.val+1))
    linarith only [u,v,a₁,a₂,a₃]
  exact ⟨fun _ => univ,fun _ => by rw [card_univ]; omega,
    fun z p e low => (h ⟨z,p,e,low⟩).elim⟩

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The sampling bound only pays for the bins of a list and one exceptional set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {M N t : ℕ}

def TestsAt (M : ℕ) (p : Fin (8*N) → Fin (width t) → B) : Prop :=
  ∀ (s : Finset B) (z : B → ℂ), 16 * width t * s.card ≤ Fintype.card B →
    (∀ i, ‖z i‖ = 1) → ∃ l : Fin M × Bool → Finset B,
      (∀ j : Fin M, ‖∑ i, (z i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ) →
        ∀ i ∈ l (j,true), ∀ k ∈ l (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z k)^(j.val+1)‖) ∧
      ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
        ∀ v ∈ U, (∀ i, p v i ∉ s) ∧ ∀ j, ∃ i, p v i ∈ l j

theorem bin_tuples [Nonempty B] (big : 6000001 ≤ t)
    (cap : Fintype.card (Fin M × Bool) ≤ t^691462)
    (size : Fintype.card (Finset B × (B → Stamp M)) ≤ 2^N) :
    ∃ p : Fin (8*N) → Fin (width t) → B, TestsAt M p := by
  let C := Finset B × (B → Stamp M)
  choose a g f using fun (q : B → Stamp M) (j : Fin M) => stamp_sets q j
  let l := fun (q : B → Stamp M) (v : Fin M × Bool) => a q v.1 v.2
  let ok (c : C) := 16 * width t * c.1.card ≤ Fintype.card B
  let bad (c : C) : Finset (Fin (width t) → B) :=
    if ok c then tests (width t) c.1 (l c.2) else ∅
  have rate (c : C) : 8 * (bad c).card ≤ Fintype.card (Fin (width t) → B) := by
    by_cases h : ok c
    · rw [show bad c = _ from ite_eq_left h]
      exact tests_small c.1 (l c.2) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
        h (fun i => sampling_rate big (g c.2 i.1 i.2) cap)
    simp [bad,h]
  obtain ⟨p,hp⟩ := simultaneous bad rate size
  refine ⟨p,?_⟩
  intro s z tiny unit
  let c : C := (s,phaseStamp M z unit)
  have lo := hp c
  let U := (univ.filter fun i => p i ∈ bad c)ᶜ
  refine ⟨l c.2,fun j => f c.2 j z unit rfl,U,by unfold U; rw [card_compl,Fintype.card_fin]; omega,?_⟩
  intro v hv
  have h : p v ∉ bad c := fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show bad c = tests (width t) s (l c.2) from ite_eq_left (show ok c from tiny)] at h
  exact ⟨fun i hi => h (mem_union.mpr (Or.inl (visits i hi))),
    fun j => does_hit fun e => h (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))⟩

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single deterministic choice of index tuples detects every admissible order and spectral list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] [Nonempty B] {H M N t r : ℕ} {ε : ℝ}

structure Moments (z : B → ℂ) (H r : ℕ) (ε : ℝ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  small : ∀ j, 0 < j → j < r → ‖∑ i, (z i)^j‖ ≤ Fintype.card B / (100:ℝ)
  high : ∀ j < H, Fintype.card B - ‖∑ i, ((z i)^r)^j‖ ≤ Fintype.card B * ε^2

theorem sampled_order {p : Fin (8*N) → Fin (width t) → B}
    (u : TestsAt M p) (a : Fin (width t))
    (pos : 0 < H) (rp : 0 < r) (size : r ≤ M)
    {z : B → ℂ} (m : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1) :
    ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
      ∀ v ∈ U, Good H r (ratios z a (p v)) := by
  obtain ⟨s,tiny,arc⟩ := adequate_arc (fun i => (z i)^r)
    (fun i => by rw [norm_pow,m.unit,one_pow]) pos m.high low
  obtain ⟨l,e,U,hu,g⟩ := u s z tiny m.unit
  refine ⟨U,hu,?_⟩
  intro v hv
  obtain ⟨free,hit⟩ := g v hv
  exact Good.of_hits m.unit rp size l (fun j h => e j (m.small _ (by omega) h)) hit (fun i j => arc _ (free i) _ (free j))

omit [Nonempty B] in
theorem Moments.perm {z : B → ℂ} (m : Moments z H r ε) (σ : Equiv.Perm B) :
    Moments (z ∘ σ) H r ε := by
  refine ⟨fun _ => m.unit _,?_,?_⟩
  · intro j jp hj
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => (z i)^j)]
    exact m.small _ jp hj
  intro j hj
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => ((z i)^r)^j)]
  exact m.high j hj

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Multiply the interpolating kernels on the chosen tuples. The estimates hold separately for every permutation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H t : ℕ} {a ε : ℝ}

theorem product_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2)
    (v : Fin (8*N) → ℂ) (bound : ∀ i, ‖v i‖ ≤ weight N)
    {U : Finset (Fin (8*N))} (large : 4*N ≤ U.card) (small : ∀ i ∈ U, ‖v i‖ ≤ a) :
    ‖∏ i, v i‖ ≤ a^N := by
  have a1 : a ≤ 1 := ah.trans (by norm_num)
  have x : ‖∏ i ∈ univ \ U, v i‖ ≤ 2 := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => bound i)).trans ?_
    rw [prod_const]
    refine (pow_le_pow_right₀ (weight_one N) ?_).trans (weight_power np)
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have y : ‖∏ i ∈ U, v i‖ ≤ a^(N+N) := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) small).trans ?_
    rw [prod_const]
    exact pow_le_pow_of_le_one ap a1 (by omega)
  rw [← prod_sdiff (subset_univ U),norm_mul]
  refine (mul_le_mul x y (norm_nonneg _) (by norm_num)).trans ?_
  rw [pow_add,← mul_assoc]
  have b : a^N ≤ 1/2 := (pow_le_of_le_one ap a1 np.ne').trans ah
  exact mul_le_of_le_one_left (by positivity) (by linarith only [b])

variable {B : Type} [Fintype B] [Nonempty B]
  (f : Interpolator M m H (weight N) (Fin (width t)))
  (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t))

def trial (z : B → ℂ) := ∏ v, f.eval (ratios z i (p v))

omit [Fintype B] [Nonempty B] in
theorem trial_one : trial f p i (1 : B → ℂ) = 1 := by
  have e (v : Fin (8*N)) : ratios (1 : B → ℂ) i (p v) = 1 := by ext1; simp [ratios]
  simp [trial,e,f.exact_one]

omit [Fintype B] [Nonempty B] in
theorem trial_bound (np : 0 < N) (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) :
    ‖trial f p i z‖ ≤ 2 := by
  rw [trial,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun v _ => f.bound _ (ratios_unit z unit i (p v)))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact weight_power np

theorem trial_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2) (hp : 0 < H)
    (u : TestsAt M p) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M)
    {z : B → ℂ} (mom : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1)
    (room : weight N * (m * (width t * (((128*M:ℕ):ℝ)*(32/H)))) ≤ a) :
    ‖trial f p i z‖ ≤ a^N := by
  obtain ⟨U,hU,hg⟩ := sampled_order u i hp (by omega) hi mom low
  refine product_small np ap ah _ (fun v => f.bound _ (ratios_unit z mom.unit i (p v))) hU ?_
  intro v hv
  have e := f.close lo hi (hg v hv)
  rw [Fintype.card_fin] at e
  exact e.trans room

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The real part of the permutation average is a bounded short-order detector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H t : ℕ} {a ε : ℝ}
  {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

def average (B : Type) [Fintype B] [DecidableEq B] (g : Equiv.Perm B → ℂ) :=
  (Fintype.card (Equiv.Perm B):ℂ)⁻¹ * ∑ σ, g σ

omit [Nonempty B] in
theorem average_one (g : Equiv.Perm B → ℂ) (h : ∀ σ, g σ = 1) : average B g = 1 := by
  have e : 0 < Fintype.card (Equiv.Perm B) := Fintype.card_pos
  simp [average,h,e.ne']

omit [Nonempty B] in
theorem average_abs (g : Equiv.Perm B → ℂ) {b : ℝ} (h : ∀ σ, ‖g σ‖ ≤ b) :
    |(average B g).re| ≤ b := by
  have e : 0 < Fintype.card (Equiv.Perm B) := Fintype.card_pos
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [average,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ (fun σ _ => h σ)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

variable (f : Interpolator M m H (weight N) (Fin (width t)))
  (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t))

def detector (z : B → ℂ) : ℝ := (average B (fun σ => trial f p i (z ∘ σ))).re

omit [Nonempty B] in
theorem detector_one : detector f p i 1 = 1 := by
  change (average B (fun _ => trial f p i 1)).re = 1
  rw [average_one _ (fun _ => trial_one f p i),Complex.one_re]

omit [Nonempty B] in
theorem detector_bound (np : 0 < N) (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) :
    |detector f p i z| ≤ 2 :=
  average_abs _ (fun σ => trial_bound f p i np (z ∘ σ) (fun _ => unit _))

theorem detector_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2) (hp : 0 < H)
    (u : TestsAt M p) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M)
    {z : B → ℂ} (mom : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1)
    (room : weight N * (m * (width t * (((128*M:ℕ):ℝ)*(32/H)))) ≤ a) :
    |detector f p i z| ≤ a^N :=
  average_abs _ (fun σ => trial_small f p i np ap ah hp u lo hi (mom.perm σ) low room)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Degree bookkeeping for ordinary and conjugate variables before averaging over permutations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {n m : ℕ}

def atom (p q : ℕ) (z : ℂ) := z^p * conj z^q

def length (s : Finset B) (p q : B → ℕ) := ∑ i ∈ s, (p i + q i)

def monomial (s : Finset B) (p q : B → ℕ) (z : B → ℂ) := ∏ i ∈ s, atom (p i) (q i) (z i)

inductive Word {B : Type} [Fintype B] (n : ℕ) : ((B → ℂ) → ℂ) → Prop
| basic (p q : B → ℕ) (low : length univ p q ≤ n) : Word n (monomial univ p q)
| scale (z : ℂ) {f} (h : Word n f) : Word n (fun x => z * f x)
| add {f g} (a : Word n f) (b : Word n g) : Word n (fun x => f x + g x)

variable {f g : (B → ℂ) → ℂ}

theorem atom_add (p q r s : ℕ) (z : ℂ) :
    atom (p+r) (q+s) z = atom p q z * atom r s z := by
  simp only [atom,pow_add]
  ac_rfl

theorem monomial_mul (p q r s : B → ℕ) (z : B → ℂ) :
    monomial univ (p+r) (q+s) z = monomial univ p q z * monomial univ r s z := by
  simp only [monomial,Pi.add_apply,atom_add,prod_mul_distrib]

theorem length_add (p q r s : B → ℕ) :
    length univ (p+r) (q+s) = length univ p q + length univ r s := by
  rw [length,length,length,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by simp only [Pi.add_apply]; omega)

namespace Word

theorem mono (h : Word n f) (e : n ≤ m) : Word m f := by
  induction h with
  | basic p q u => exact basic p q (u.trans e)
  | scale z _ ih => exact scale z ih
  | add _ _ i j => exact add i j

theorem const (z : ℂ) : Word (B := B) n (fun _ => z) := by
  have p := basic (B := B) (n := n) 0 0 (by simp [length])
  simpa only [monomial,Pi.zero_apply,atom,pow_zero,mul_one,prod_const_one] using scale z p

theorem left (p q : B → ℕ) (lp : length univ p q ≤ m) (h : Word n g) :
    Word (m+n) (fun z => monomial univ p q z * g z) := by
  induction h with
  | basic r s l =>
    have e := basic (n := m+n) (p+r) (q+s)
      (by rw [length_add]; exact Nat.add_le_add lp l)
    simpa only [show monomial univ (p+r) (q+s) =
      (fun z => monomial univ p q z * monomial univ r s z) from funext (monomial_mul p q r s)] using e
  | scale c _ ih =>
    simpa only [mul_left_comm c] using scale c ih
  | add _ _ a b =>
    simpa only [mul_add] using add a b

theorem mul (a : Word m f) (b : Word n g) :
    Word (m+n) (fun z => f z * g z) := by
  induction a with
  | basic p q lp => exact left _ _ lp b
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | add _ _ i j => simpa only [add_mul] using add i j

theorem right (h : Word n f) (c : ℂ) : Word n (fun z => f z*c) := by
  simpa only [mul_comm c] using scale c h

theorem pow (h : Word n f) (l : ℕ) : Word (n*l) (fun z => (f z)^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const _
  | succ l ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

end Word

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Eliminate one distinct index by swapping its preimage with every unused label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] [DecidableEq B] {s : Finset B} {a : B}

def symmetricSum (s : Finset B) (p q : B → ℕ) (z : B → ℂ) :=
  ∑ σ : Equiv.Perm B, monomial s p q (z ∘ σ)

theorem swap_sum {b : B} (ha : a ∉ s) (hb : b ∉ s) (p q : B → ℕ) (z : B → ℂ) :
    ∑ σ : Equiv.Perm B, atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ) =
      symmetricSum (insert a s) p q z := by
  let τ : Equiv.Perm B := Equiv.swap a b
  have fix (i : B) (hi : i ∈ s) : τ i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hi)) (fun e => hb (e ▸ hi))
  rw [symmetricSum,← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm B => monomial (insert a s) p q (z ∘ σ))]
  apply sum_congr rfl
  intro σ _
  unfold monomial
  rw [prod_insert ha]
  change _ = atom (p a) (q a) (z (σ (τ a))) * _
  rw [show τ a = b from Equiv.swap_apply_left _ _]
  congr 1
  apply prod_congr rfl
  intro i hi
  change _ = atom (p i) (q i) (z (σ (τ i)))
  rw [fix i hi]
  rfl

theorem symmetric_identity (ha : a ∉ s) (p q : B → ℕ) (z : B → ℂ) :
    ((sᶜ).card:ℂ) * symmetricSum (insert a s) p q z =
      (∑ i, atom (p a) (q a) (z i)) * symmetricSum s p q z -
      ∑ b ∈ s, ∑ σ : Equiv.Perm B,
        atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ) := by
  let f (b : B) (σ : Equiv.Perm B) :=
    atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ)
  have e : ∑ b ∈ sᶜ, ∑ σ, f b σ = ((sᶜ).card:ℂ)*symmetricSum (insert a s) p q z := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ h => swap_sum ha (mem_compl.mp h) p q z)
  rw [← e,eq_sub_iff_add_eq,add_comm]
  change (∑ b ∈ s, ∑ σ, f b σ) + _ = _
  rw [sum_add_sum_compl,sum_comm,symmetricSum,mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  dsimp only [f]
  rw [← sum_mul,Equiv.sum_comp σ (fun b => atom (p a) (q a) (z b))]

def augment (p : B → ℕ) (a b : B) (i : B) := (if i = b then p a else 0) + p i

omit [Fintype B] in
theorem merge_cost {b : B} (ha : a ∉ s) (hb : b ∈ s) (p q : B → ℕ) :
    length s (augment p a b) (augment q a b) = length (insert a s) p q := by
  unfold length augment
  rw [sum_insert ha]
  simp only [sum_add_distrib,sum_ite_eq',hb,ite_true]
  omega

omit [Fintype B] in
theorem merge_atom {b : B} (hb : b ∈ s) (p q : B → ℕ) (a : B) (z : B → ℂ) :
    monomial s (augment p a b) (augment q a b) z =
      atom (p a) (q a) (z b) * monomial s p q z := by
  unfold monomial augment
  simp only [atom_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem b hb]
  · simp
  intro j _ ne
  simp [ne,atom]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Complex-valued functions of a real row space. The real and imaginary parts keep the same degree budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {I : Type} {W : Submodule ℝ (I → ℝ)} {m n : ℕ} {f g : I → ℂ}

structure Degree (W : Submodule ℝ (I → ℝ)) (n : ℕ) (f : I → ℂ) : Prop where
  re : (fun i => (f i).re) ∈ W^n
  im : (fun i => (f i).im) ∈ W^n

namespace Degree

theorem mono (a : Degree W m f) (one : (1 : I → ℝ) ∈ W) (l : m ≤ n) :
    Degree W n f :=
  ⟨row_power_mono one l a.re,row_power_mono one l a.im⟩

theorem add (a : Degree W n f) (b : Degree W n g) : Degree W n (fun i => f i+g i) :=
  ⟨(W^n).add_mem a.re b.re,(W^n).add_mem a.im b.im⟩

theorem sub (a : Degree W n f) (b : Degree W n g) : Degree W n (fun i => f i-g i) :=
  ⟨(W^n).sub_mem a.re b.re,(W^n).sub_mem a.im b.im⟩

theorem conjugate (a : Degree W n f) : Degree W n (fun i => conj (f i)) :=
  ⟨a.re,(W^n).neg_mem a.im⟩

theorem mul (a : Degree W m f) (b : Degree W n g) : Degree W (m+n) (fun i => f i*g i) := by
  constructor <;> simp only [Complex.mul_re,Complex.mul_im]
  · rw [pow_add]
    exact (W^m*W^n).sub_mem (Submodule.mul_mem_mul a.re b.re)
      (Submodule.mul_mem_mul a.im b.im)
  rw [pow_add]
  exact (W^m*W^n).add_mem (Submodule.mul_mem_mul a.re b.im)
    (Submodule.mul_mem_mul a.im b.re)

theorem scale (a : Degree W n f) (c : ℂ) : Degree W n (fun i => c * f i) := by
  constructor <;> simp only [Complex.mul_re,Complex.mul_im]
  · exact (W^n).sub_mem ((W^n).smul_mem c.re a.re) ((W^n).smul_mem c.im a.im)
  exact (W^n).add_mem ((W^n).smul_mem c.re a.im) ((W^n).smul_mem c.im a.re)

theorem const (c : ℂ) : Degree W 0 (fun _ => c) := by
  have h : Degree W 0 (fun _ => 1) := by
    rw [show (fun _ : I => (1:ℂ)) = (1 : I → ℂ) from rfl]
    constructor
    · rw [pow_zero]
      exact Submodule.one_le.mp le_rfl
    exact (W^0).zero_mem
  simpa only [mul_one] using h.scale c

theorem sum {A : Type} (s : Finset A) (f : A → I → ℂ)
    (h : ∀ j ∈ s, Degree W n (f j)) :
    Degree W n (fun i => ∑ j ∈ s, f j i) := by
  constructor
  · have v := (W^n).sum_mem (fun j hj => (h j hj).re)
    convert v using 1
    ext i
    rw [Complex.re_sum,Finset.sum_apply]
  have v := (W^n).sum_mem (fun j hj => (h j hj).im)
  convert v using 1
  ext i
  rw [Complex.im_sum,Finset.sum_apply]

theorem cancel {c : ℂ} (a : Degree W n (fun i => c*f i)) (ne : c ≠ 0) : Degree W n f := by
  simpa only [inv_mul_cancel_left₀ ne] using a.scale c⁻¹

end Degree

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! On the unit circle a conjugate power cancels an ordinary power at the same index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B I : Type} [Fintype B] {W : Submodule ℝ (I → ℝ)} {z : I → B → ℂ}

structure PowerSums (W : Submodule ℝ (I → ℝ)) (z : I → B → ℂ) : Prop where
  one : (1 : I → ℝ) ∈ W
  unit : ∀ i j, ‖z i j‖ = 1
  power : ∀ j, Degree W j (fun i => ∑ b, (z i b)^j)

theorem atom_first {x : ℂ} (u : ‖x‖ = 1) {p q : ℕ} (h : q ≤ p) :
    atom p q x = x^(p-q) := by
  rw [atom,← Nat.sub_add_cancel h,pow_add,mul_assoc,← mul_pow,self u,one_pow,mul_one,
    Nat.add_sub_cancel]

theorem atom_second {x : ℂ} (u : ‖x‖ = 1) {p q : ℕ} (h : p ≤ q) :
    atom p q x = conj (x^(q-p)) := by
  rw [atom,← Nat.sub_add_cancel h,pow_add,mul_left_comm,← mul_pow,self u,one_pow,mul_one,
    Nat.add_sub_cancel,map_pow]

theorem PowerSums.atom_degree (v : PowerSums W z) (p q : ℕ) :
    Degree W (p+q) (fun i => ∑ b, atom p q (z i b)) := by
  rcases le_total q p with h|h
  · simp_rw [atom_first (v.unit _ _) h]
    exact (v.power _).mono v.one (by omega)
  simp_rw [atom_second (v.unit _ _) h,← map_sum]
  exact (v.power _).conjugate.mono v.one (by omega)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Build the detector by the Laurent word operations, with an explicit degree for the entire tuple product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {m n L : ℕ}

namespace Word

theorem sum {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, Word n (f i)) : Word n (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, Word n (f i)) : Word (n*s.card) (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem single (i : B) (p q : ℕ) : Word (p+q) (fun z : B → ℂ => atom p q (z i)) := by
  let a := fun j : B => if j = i then p else 0
  let b := fun j : B => if j = i then q else 0
  have d : length univ a b = p+q := by simp [length,a,b,sum_add_distrib]
  have e : monomial univ a b = fun z => atom p q (z i) := by
    ext1 z
    rw [monomial,prod_eq_single_of_mem i (mem_univ i)]
    · simp [a,b]
    intro j _ h
    simp [a,b,h,atom]
  rw [← e]
  exact basic a b d.le

theorem idx (i : B) : Word 1 (fun z : B → ℂ => z i) := by
  simpa only [atom,pow_zero,pow_one,mul_one] using single i 1 0

theorem invIdx (i : B) : Word 1 (fun z : B → ℂ => conj (z i)) := by
  simpa only [atom,pow_zero,pow_one,one_mul,Nat.zero_add] using single i 0 1

theorem axis_degree {f : (B → ℂ) → ℂ} (a : Word n f) (L : ℕ) :
    Word (n*L) (fun z => axis L (f z)) := by
  apply scale
  apply sum (range L) (fun i z => (f z)^i)
  intro i hi
  exact (a.pow i).mono (Nat.mul_le_mul_left _ (mem_range.mp hi).le)

end Word

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The degree grows linearly in the cutoff for the order and in the number of sampled tuples. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B C : Type} {N M H m L t : ℕ} [Fintype B] [Fintype C]

theorem kernel_degree (x : C → ℂ) (i : C) (p : C → B) (L m : ℕ) :
    Word (2*L*Fintype.card C*m) (fun z => kernel L m x (ratios z i p)) := by
  let v (j : C) (z : B → ℂ) := axis L (ratios z i p j * conj (x j))
  have u (j : C) : Word (2*L) (v j) :=
    (((Word.idx (p j)).mul (Word.invIdx (p i))).right _).axis_degree L
  have h := (Word.prod univ v (fun j _ => u j)).pow m
  rw [card_univ] at h
  exact h

def orderDegree (N t M m : ℕ) := 2*(128*M)*width t*m*(8*N)

theorem trial_degree (f : Interpolator M m H (weight N) (Fin (width t)))
    (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t)) :
    Word (orderDegree N t M m) (trial f p i) := by
  have v (q : Fin (8*N)) : Word (2*(128*M)*width t*m)
      (fun z => f.eval (ratios z i (p q))) := by
    apply Word.sum (univ : Finset f.S) (fun x z =>
      f.c x * kernel (128*M) m x.val (ratios z i (p q)))
    intro j _
    have h := (kernel_degree j.val i (p q) (128*M) m).scale (f.c j)
    rw [Fintype.card_fin] at h
    exact h
  have h := Word.prod univ (fun q z => f.eval (ratios z i (p q))) (fun q _ => v q)
  rw [card_univ,Fintype.card_fin] at h
  exact h

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
