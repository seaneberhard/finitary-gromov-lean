/- Growth project. 27 December 2026. Apache-2.0.
   Adapts polynomial and trace calculations from PowerGap.LaurentWords,
   WordDegree, CircleKernel and SymmetricDegree. See the base repository
   for credits. Degree of matrix entries adapted from TraceRows. -/
module
public import PowerGap.SymmetricDegree
public import PowerGap.DiscPhases
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PowerGap.TraceRows
public import PowerGap.FrontDetectCard
public import PowerGap.PowerQuiet

/-! Polynomials in the eigenvalues with no conjugates before choosing the reference phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {n m : ℕ}

inductive HolWord {B : Type} [Fintype B] (n : ℕ) : ((B → ℂ) → ℂ) → Prop
| basic (p : B → ℕ) (low : length univ p 0 ≤ n) : HolWord n (monomial univ p 0)
| scale (z : ℂ) {f} (h : HolWord n f) : HolWord n (fun x => z * f x)
| add {f g} (a : HolWord n f) (b : HolWord n g) : HolWord n (fun x => f x + g x)

variable {f g : (B → ℂ) → ℂ}

namespace HolWord

theorem mono (h : HolWord n f) (e : n ≤ m) : HolWord m f := by
  induction h with
  | basic p u => exact basic p (u.trans e)
  | scale z _ ih => exact scale z ih
  | add _ _ i j => exact add i j

theorem const (z : ℂ) : HolWord (B := B) n (fun _ => z) := by
  have p := basic (B := B) (n := n) 0 (by simp [length])
  simpa only [monomial,Pi.zero_apply,atom,pow_zero,mul_one,prod_const_one] using scale z p

theorem left (p : B → ℕ) (lp : length univ p 0 ≤ m) (h : HolWord n g) :
    HolWord (m+n) (fun z => monomial univ p 0 z * g z) := by
  induction h with
  | basic r l =>
    have e := basic (n := m+n) (p+r)
      (by simpa only [add_zero] using (length_add p 0 r 0).trans_le (Nat.add_le_add lp l))
    simpa only [show monomial univ (p+r) 0 =
      (fun z => monomial univ p 0 z * monomial univ r 0 z) from funext (fun z => by simpa only [add_zero] using monomial_mul p 0 r 0 z)] using e
  | scale c _ ih =>
    simpa only [mul_left_comm c] using scale c ih
  | add _ _ a b =>
    simpa only [mul_add] using add a b

theorem mul (a : HolWord m f) (b : HolWord n g) :
    HolWord (m+n) (fun z => f z * g z) := by
  induction a with
  | basic p lp => exact left _ lp b
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | add _ _ i j => simpa only [add_mul] using add i j

theorem right (h : HolWord n f) (c : ℂ) : HolWord n (fun z => f z*c) := by
  simpa only [mul_comm c] using scale c h

theorem pow (h : HolWord n f) (l : ℕ) : HolWord (n*l) (fun z => (f z)^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const _
  | succ l ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

theorem sum {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, HolWord n (f i)) : HolWord n (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, HolWord n (f i)) : HolWord (n*s.card) (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem idx (i : B) : HolWord 1 (fun z : B → ℂ => z i) := by
  let a := fun j : B => if j = i then 1 else 0
  have d : length univ a 0 = 1 := by simp [length,a]
  have e : monomial univ a 0 = fun z => z i := by
    ext1 z
    rw [monomial,prod_eq_single_of_mem i (mem_univ i)]
    · simp [a,atom]
    intro j _ h
    simp [a,h,atom]
  rw [← e]
  exact basic a d.le

theorem axis_degree {f : (B → ℂ) → ℂ} (a : HolWord n f) (L : ℕ) :
    HolWord (n*L) (fun z => axis L (f z)) := by
  apply scale
  apply sum (range L) (fun i z => (f z)^i)
  intro i hi
  exact (a.pow i).mono (Nat.mul_le_mul_left _ (mem_range.mp hi).le)

end HolWord

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Symmetric polynomial evaluation for contractions using ordinary power sums. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B I : Type} [Fintype B] {W : Submodule ℝ (I → ℝ)}
  {z : I → B → ℂ} {n : ℕ}

structure Ordinary (W : Submodule ℝ (I → ℝ)) (z : I → B → ℂ) : Prop where
  one : (1 : I → ℝ) ∈ W
  power : ∀ j, Degree W j (fun i => ∑ b, (z i b)^j)

theorem Ordinary.positive (v : Ordinary W z) (p q : ℕ) (hq : q = 0) :
    Degree W (p+q) (fun i => ∑ b, atom p q (z i b)) := by
  subst q
  simpa only [atom,pow_zero,mul_one,add_zero] using v.power p

variable [DecidableEq B]

theorem Ordinary.symmetric (v : Ordinary W z) (s : Finset B) (p q : B → ℕ) (hq : q = 0) :
    Degree W (length s p q) (fun i => symmetricSum s p q (z i)) := by
  induction s using Finset.induction_on generalizing p q with
  | empty =>
    simp only [symmetricSum,length,monomial,prod_empty,sum_empty]
    exact Degree.const _
  | @insert a s ha ih =>
    have cp : ((sᶜ).card:ℂ) ≠ 0 := by
      have g := card_pos.mpr (show (sᶜ).Nonempty from ⟨a,mem_compl.mpr ha⟩)
      exact_mod_cast g.ne'
    apply Degree.cancel (c := ((sᶜ).card:ℂ)) _ cp
    simp_rw [symmetric_identity ha]
    apply Degree.sub
    · have e : length (insert a s) p q = (p a+q a) + length s p q := sum_insert ha
      rw [e]
      exact (v.positive (p a) (q a) (by rw [hq]; rfl)).mul (ih p q hq)
    apply Degree.sum s (fun b i => ∑ σ : Equiv.Perm B,
      atom (p a) (q a) (z i (σ b)) * monomial s p q (z i ∘ σ))
    intro b hb
    have g := ih (augment p a b) (augment q a b) (by rw [hq]; ext i; simp [augment])
    rw [merge_cost ha hb] at g
    simpa only [symmetricSum,merge_atom hb,Function.comp_apply] using g

def based (z : B → ℂ) (a : B) (σ : Equiv.Perm B) (i : B) := z (σ i) * conj (z a)

theorem monomial_based (p : B → ℕ) (x : B → ℂ) :
    (∑ a, ∑ σ : Equiv.Perm B, monomial univ p 0 (based x a σ)) =
    symmetricSum univ p 0 x * conj (∑ a, x a ^ length univ p 0) := by
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [symmetricSum,sum_mul]
  apply sum_congr rfl
  intro σ _
  simp only [monomial,atom,Pi.zero_apply,pow_zero,mul_one,based,mul_pow,
    prod_mul_distrib,Function.comp_apply,map_pow,length,add_zero,Finset.prod_pow_eq_pow_sum]

theorem Ordinary.based_degree (v : Ordinary W z) {f : (B → ℂ) → ℂ} (h : HolWord n f) :
    Degree W (n+n) (fun i => ∑ a, ∑ σ : Equiv.Perm B, f (based (z i) a σ)) := by
  induction h with
  | basic p l =>
    simp_rw [monomial_based]
    exact ((v.symmetric univ p 0 rfl).mul (v.power _).conjugate).mono v.one (Nat.add_le_add l l)
  | scale c _ ih =>
    simp_rw [← mul_sum]
    exact ih.scale c
  | add _ _ a b =>
    simp_rw [sum_add_distrib]
    exact a.add b

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Keep track of holomorphic degree, size and variation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {C : Type} {f g : (C → ℂ) → ℂ} {n m : ℕ} {a b : ℝ}

def UnitTuple (x : C → ℂ) : Prop := ∀ i, ‖x i‖ = 1

def InDisk (x : C → ℂ) : Prop := ∀ i, ‖x i‖ ≤ 1

theorem UnitTuple.inDisk {x : C → ℂ} (u : UnitTuple x) : InDisk x := fun i => (u i).le

structure Bound (n : ℕ) (b : ℝ) (f : (C → ℂ) → ℂ) : Prop where
  nonneg : 0 ≤ b
  cost : ∀ {B : Type} [Fintype B] (p : C → B),
    HolWord n (fun z => f (z ∘ p))
  size : ∀ x, InDisk x → ‖f x‖ ≤ b
  step : ∀ x y, InDisk x → InDisk y → ∀ e : ℝ, 0 ≤ e →
    (∀ i, ‖x i-y i‖ ≤ e) → ‖f x-f y‖ ≤ b*e

namespace Bound

theorem weaken (h : Bound n a f) (l : n ≤ m) (w : a ≤ b) : Bound m b f :=
  ⟨h.nonneg.trans w,fun p => (h.cost p).mono l,
    fun x u => (h.size x u).trans w,
    fun x y u v e he close => (h.step x y u v e he close).trans
      (mul_le_mul_of_nonneg_right w he)⟩

theorem const (c : ℂ) (h : ‖c‖ ≤ b) (n : ℕ) : Bound (C:=C) n b (fun _ => c) := by
  have k := (norm_nonneg c).trans h
  refine ⟨k,fun _ => HolWord.const _,fun _ _ => h,?_⟩
  intro x y u v e he _
  rw [sub_self,norm_zero]
  exact mul_nonneg k he

theorem add (h : Bound n a f) (k : Bound n b g) :
    Bound n (a+b) (fun x => f x + g x) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,fun p => (h.cost p).add (k.cost p),?_,?_⟩
  · intro x v
    exact (norm_add_le _ _).trans (add_le_add (h.size _ v) (k.size _ v))
  intro x y u v e he r
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.step x y u v e he r) (k.step x y u v e he r))

theorem scale (h : Bound n a f) (c : ℂ) (hc : ‖c‖ ≤ b) :
    Bound n (b*a) (fun x => c * f x) := by
  have k := (norm_nonneg c).trans hc
  refine ⟨mul_nonneg k h.nonneg,fun p => (h.cost p).scale c,?_,?_⟩
  · intro x u
    rw [norm_mul]
    exact mul_le_mul hc (h.size _ u) (norm_nonneg _) k
  intro x y u v e he r
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul hc (h.step x y u v e he r) (norm_nonneg _) k

theorem mul (h : Bound n a f) (k : Bound m b g) :
    Bound (n+m) (2*a*b) (fun x => f x * g x) := by
  have ha := h.nonneg
  have hb := k.nonneg
  refine ⟨by positivity,fun p => (h.cost p).mul (k.cost p),?_,?_⟩
  · intro x v
    rw [norm_mul]
    apply (mul_le_mul (h.size _ v) (k.size _ v) (norm_nonneg _) ha).trans
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg ha hb) (by norm_num)
  intro x y u v e he r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f y * g x) _).trans ?_
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (h.step x y u v e he r) (k.size _ u) (norm_nonneg _) (mul_nonneg ha he))
    (mul_le_mul (h.size _ v) (k.step x y u v e he r) (norm_nonneg _) ha)).trans ?_
  exact le_of_eq (by ring)

theorem sum {I : Type} (s : Finset I) (w : I → (C → ℂ) → ℂ)
    (h : ∀ i ∈ s, Bound n a (w i)) :
    Bound n (s.card * a) (fun x => ∑ i ∈ s, w i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    exact const _ (by simp) _
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    rw [add_comm (_ * a)]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {I : Type} (s : Finset I) (w : I → (C → ℂ) → ℂ)
    (h : ∀ i ∈ s, Bound n a (w i)) :
    Bound (n*s.card) ((2*a)^s.card) (fun x => ∏ i ∈ s, w i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero]
    exact const _ (by simp) _
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,pow_succ']
    rw [Nat.add_comm]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Bound

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Geometric averages on the closed unit disk. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {x y : ℂ} {L : ℕ}

theorem disk_mul (a : ‖x‖ ≤ 1) (b : ‖y‖ = 1) : ‖x * conj y‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_conj,b,mul_one]
  exact a

theorem axis_disk (lp : 0 < L) (a : ‖x‖ ≤ 1) : ‖axis L x‖ ≤ 1 := by
  rw [axis,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have t (i : ℕ) (_ : i ∈ range L) : ‖x^i‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) a
  exact (sum_le_sum t).trans_eq (by simp)

theorem axis_disk_lip (lp : 0 < L) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) :
    ‖axis L x - axis L y‖ ≤ L*‖x-y‖ := by
  rw [axis,axis,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (show 0 < (L:ℝ) by positivity),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have e (i : ℕ) (h : i ∈ range L) : ‖x^i-y^i‖ ≤ L*‖x-y‖ :=
    (powers_lip a b i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp h).le) (norm_nonneg _))
  exact (sum_le_sum e).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! At each new order, isolate a point on that grid while retaining zeros at every lower order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {C : Type} {L r s : ℕ} {x z : C → ℂ}

def Grid (r : ℕ) (z : C → ℂ) : Prop := ∀ i, (z i)^r = 1

def NewAt (r : ℕ) (z : C → ℂ) : Prop :=
  Grid r z ∧ ∀ s ∈ Ico 1 r, ¬ Grid s z

theorem Grid.unit (g : Grid r z) (rp : 0 < r) : UnitTuple z :=
  fun i => Complex.norm_eq_one_of_pow_eq_one (g i) rp.ne'

theorem geom_zero {w : ℂ} (p : w^r = 1) (ne : w ≠ 1) :
    ∑ j ∈ range r, w^j = 0 := by
  have a := geom_sum_mul w r
  rw [p,sub_self] at a
  exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr ne)

theorem root_gap {w : ℂ} (rp : 0 < r) (p : w^r = 1) (ne : w ≠ 1) :
    ‖(w-1)⁻¹‖ ≤ 2*(r:ℝ) := by
  have u := Complex.norm_eq_one_of_pow_eq_one p rp.ne'
  have v : 0 < ‖w-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rw [norm_inv, inv_le_iff_one_le_mul₀ v]
  by_contra! a
  have b := sum_lower (H:=r) u (by nlinarith)
  rw [geom_zero p ne,norm_zero] at b
  have : (0:ℝ) < r := by positivity
  linarith

def gate (i : C) (w : ℂ) (s : ℕ) (x : C → ℂ) :=
  (w-1)⁻¹*((x i)^s-1)

theorem bound_gate (i : C) (rp : 0 < r) (hr : r ≤ L) (hs : s ≤ L)
    (p : (z i ^ s)^r = 1) (ne : z i ^ s ≠ 1) :
    Bound L (4*(L:ℝ)^2) (gate i (z i ^ s) s) := by
  have b : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have a := (root_gap rp p ne).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨by positivity,?_,?_,?_⟩
  · intro B _ q
    have e := (HolWord.idx (q i)).pow s
    simp only [gate,Function.comp_apply,sub_eq_add_neg]
    exact ((e.mono (by simpa only [one_mul] using hs : 1*s ≤ L)).add (HolWord.const (-1))).scale _
  · intro y u
    rw [gate,norm_mul]
    have c := norm_sub_le ((y i)^s) (1:ℂ)
    rw [norm_pow,norm_one] at c
    have k := pow_le_one₀ (norm_nonneg _) (u i) (n:=s)
    have d := c.trans (add_le_add_left k (1:ℝ))
    exact (mul_le_mul a d (norm_nonneg _) (by positivity)).trans (by nlinarith)
  intro y w u v e he close
  rw [gate,gate,← mul_sub,sub_sub_sub_cancel_right,norm_mul]
  have t := (powers_lip (u i) (v i) s).trans
    (mul_le_mul (Nat.cast_le.mpr hs) (close i) (norm_nonneg _) (by positivity))
  refine (mul_le_mul a t (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 2*(L:ℝ)^2*e := by ring
    _ ≤ 4*(L:ℝ)^2*e := by gcongr; norm_num

def axisAt (i : C) (w : ℂ) (r : ℕ) (y : C → ℂ) := axis r (y i * conj w)

theorem bound_axisAt (i : C) (rp : 0 < r) (hr : r ≤ L) (u : UnitTuple z) :
    Bound L (L:ℝ) (axisAt i (z i) r) := by
  refine ⟨by positivity,?_,?_,?_⟩
  · intro B _ q
    have e := ((HolWord.idx (q i)).right (conj (z i))).axis_degree r
    exact e.mono (by simpa only [one_mul] using hr : 1*r ≤ L)
  · intro y v
    exact (axis_disk rp (disk_mul (v i) (u i))).trans
      (by exact_mod_cast (show 1 ≤ L by omega))
  intro y w v h e he close
  have t := axis_disk_lip rp (disk_mul (v i) (u i)) (disk_mul (h i) (u i))
  rw [← sub_mul,norm_mul,Complex.norm_conj,u i,mul_one] at t
  exact t.trans (mul_le_mul (Nat.cast_le.mpr hr) (close i) (norm_nonneg _) (by positivity))

theorem axisAt_zero (rp : 0 < r) (g : Grid r z) (h : Grid r x)
    (i : C) (d : x i ≠ z i) : axisAt i (z i) r x = 0 := by
  have hp : (x i * conj (z i))^r = 1 := by
    rw [mul_pow,← map_pow,h i,g i,map_one,mul_one]
  have ne : x i * conj (z i) ≠ 1 := by
    intro e
    have a := shift (g.unit rp i) (x i)
    rw [e,sub_self,norm_zero] at a
    exact d (sub_eq_zero.mp (norm_eq_zero.mp a.symm))
  rw [axisAt,axis,geom_zero hp ne,mul_zero]

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Enumerate tuples of a prescribed least period using their individual roots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

open Polynomial
variable {L r : ℕ}

def allTuples (L r : ℕ) : Finset (Fin L → ℂ) :=
  (univ : Finset (Fin L → ↥(nthRootsFinset r (1:ℂ)))).image
    (fun z i => (z i).val)

def layer (L r : ℕ) := (allTuples L r).filter (NewAt r)

theorem layer_iff {x : Fin L → ℂ} (rp : 0 < r) :
    x ∈ layer L r ↔ NewAt r x := by
  rw [layer,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  let z (i : Fin L) : ↥(nthRootsFinset r (1:ℂ)) :=
    ⟨x i,(mem_nthRootsFinset rp 1).mpr (h.1 i)⟩
  exact mem_image.mpr ⟨z,mem_univ _,rfl⟩

theorem layer_card (hr : r ≤ L) : (layer L r).card ≤ L^L := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have h : (nthRootsFinset r (1:ℂ)).card ≤ r := by
    rw [nthRootsFinset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  exact Nat.pow_le_pow_left (h.trans hr) _

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Simultaneous interpolation on root grids. Isolate each tuple in order of its least period. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {L r : ℕ}

def pointPrice (L : ℕ) : ℝ := 2 * (8*L^2)^L * (2*L)^L

def budget (L : ℕ) := L*L + L*L

theorem point_price_nonneg (L : ℕ) : 0 ≤ pointPrice L := by
  unfold pointPrice
  positivity

theorem selector (rp : 0 < r) (hr : r ≤ L)
    (z : Fin L → ℂ) (u : NewAt r z) :
    ∃ f : (Fin L → ℂ) → ℂ, Bound (budget L) (pointPrice L) f ∧ f z = 1 ∧
      ∀ x : Fin L → ℂ, ∀ s ∈ Icc 1 r, Grid s x → x ≠ z → f x = 0 := by
  have c : ∀ s : ℕ, ∃ i : Fin L, s ∈ Ico 1 r → (z i)^s ≠ 1 := by
    intro s
    by_cases h : s ∈ Ico 1 r
    · obtain ⟨i,ne⟩ := not_forall.mp (u.2 s h)
      exact ⟨i,fun _ => ne⟩
    exact ⟨⟨0,by omega⟩,fun a => False.elim (h a)⟩
  choose i hi using c
  let w (s : ℕ) := (z (i s))^s
  let a (x : Fin L → ℂ) := ∏ s ∈ Ico 1 r, gate (i s) (w s) s x
  let b (x : Fin L → ℂ) := ∏ j, axisAt j (z j) r x
  have e (s : ℕ) : (w s)^r = 1 := by
    rw [show w s = z (i s)^s from rfl,← pow_mul,Nat.mul_comm,pow_mul,u.1,one_pow]
  have ha : Bound (L*L) ((8*(L:ℝ)^2)^L) a := by
    have q := Bound.prod (Ico 1 r) (fun s => gate (i s) (w s) s)
      (fun s hs => bound_gate (z:=z) (i s) rp hr ((mem_Ico.mp hs).2.le.trans hr)
        (e s) (hi s hs))
    have l : (Ico 1 r).card ≤ L := by rw [Nat.card_Ico]; omega
    refine q.weaken (Nat.mul_le_mul_left _ l) ?_
    rw [show 2 * (4*(L:ℝ)^2) = 8*(L:ℝ)^2 by ring]
    have lk : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    exact pow_le_pow_right₀ (by nlinarith) l
  have hb : Bound (L*L) ((2*(L:ℝ))^L) b := by
    have q := Bound.prod univ (fun j => axisAt j (z j) r)
      (fun j _ => bound_axisAt j rp hr (u.1.unit rp))
    rw [card_univ,Fintype.card_fin] at q
    exact q
  refine ⟨_, ha.mul hb,?_,?_⟩
  · have ez : a z = 1 := by
      apply prod_eq_one
      intro s hs
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hi s hs))
    have bz : b z = 1 := by
      apply prod_eq_one
      intro j _
      rw [axisAt,self (u.1.unit rp j),axis_one rp]
    exact (congrArg₂ (· * ·) ez bz).trans (one_mul _)
  intro x s hs h ne
  obtain ⟨l,d⟩ := mem_Icc.mp hs
  rcases d.eq_or_lt with eq | lt
  · subst s
    obtain ⟨j,p⟩ := not_forall.mp (mt funext ne)
    have bz : b x = 0 :=
      prod_eq_zero (mem_univ j) (axisAt_zero rp u.1 h j p)
    exact mul_eq_zero_of_right _ bz
  have az : a x = 0 := by
    refine prod_eq_zero (mem_Ico.mpr ⟨l,lt⟩) ?_
    rw [gate,h,sub_self,mul_zero]
  exact mul_eq_zero_of_left az _

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Subtract the discrepancy on one grid at a time. Previous values and the degree bound are preserved. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {L r : ℕ}

def price (L : ℕ) : ℝ := 1 + (L^L : ℕ) * pointPrice L

theorem price_one (L : ℕ) : 1 ≤ price L :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (point_price_nonneg L))

def Exact (L r : ℕ) (f : (Fin L → ℂ) → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ x : Fin L → ℂ, ∀ s ∈ Icc 1 r, Grid s x → x ≠ 1 → f x = 0

theorem extend_grid (rp : 1 ≤ r) {f : (Fin L → ℂ) → ℂ} (h : Exact L r f)
    (b : Bound (budget L) (price L ^ r) f) (le : r+1 ≤ L) :
    ∃ g, Exact L (r+1) g ∧ Bound (budget L) (price L ^ (r+1)) g := by
  let S := layer L (r+1)
  have fresh (z : S) : NewAt (r+1) z.val := (layer_iff (by omega)).mp z.property
  choose e he a d using fun z : S => selector (by omega) le z.val (fresh z)
  let g (x : Fin L → ℂ) := f x + ∑ z : S, -f z.val * e z x
  have bound : Bound (budget L) (price L ^ (r+1)) g := by
    have addend (z : S) :
        Bound (budget L) (price L ^ r * pointPrice L)
          (fun x => -f z.val * e z x) := by
      exact (he z).scale _ (by rw [norm_neg]; exact b.size _ ((fresh z).1.unit (by omega)).inDisk)
    have k := b.add (Bound.sum univ (fun z x => -f z.val * e z x) (fun z _ => addend z))
    refine k.weaken le_rfl ?_
    rw [card_univ,Fintype.card_coe,pow_succ']
    unfold price
    have g₀ : (S.card : ℝ) ≤ ↑(L^L : ℕ) := Nat.cast_le.mpr (layer_card le)
    have p := point_price_nonneg L
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right g₀ ?_)).trans ?_
    · positivity
    exact le_of_eq (by ring)
  have unchanged (x : Fin L → ℂ) (s : ℕ) (hs : s ∈ Icc 1 (r+1))
      (w : Grid s x) (no : x ∉ S) : g x = f x := by
    have ne (z : S) : x ≠ z.val := fun h₀ => no (h₀.symm ▸ z.property)
    unfold g
    rw [sum_eq_zero (fun z _ => mul_eq_zero_of_right _ (d z x s hs w (ne z))),add_zero]
  refine ⟨g,⟨?_,?_⟩,bound⟩
  · have no : (1 : Fin L → ℂ) ∉ S := by
      intro i
      exact (fresh ⟨_,i⟩).2 1 (mem_Ico.mpr ⟨le_rfl,by omega⟩)
        (fun j => one_pow _)
    exact (unchanged _ 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩) (fun j => one_pow _) no).trans h.1
  intro x s hs w ne
  by_cases i : x ∈ S
  · let z : S := ⟨x,i⟩
    unfold g
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · rw [a z,mul_one]
      exact add_neg_cancel _
    intro y _ yn
    have yn' : x ≠ y.val := fun u => yn (Subtype.ext u.symm)
    exact mul_eq_zero_of_right _ (d y x s hs w yn')
  rw [unchanged _ _ hs w i]
  obtain ⟨l,u⟩ := mem_Icc.mp hs
  rcases u.eq_or_lt with e₀ | lt
  · subst s
    by_contra nn
    exact i ((layer_iff (by omega)).mpr ⟨w,fun j hj p =>
      nn (h.2 x j (mem_Icc.mpr ⟨(mem_Ico.mp hj).1,by have := (mem_Ico.mp hj).2; omega⟩) p ne)⟩)
  exact h.2 x s (mem_Icc.mpr ⟨l,by omega⟩) w ne

theorem interpolate_up_to (rp : 1 ≤ r) (hr : r ≤ L) :
    ∃ f, Exact L r f ∧ Bound (budget L) (price L ^ r) f := by
  induction r, rp using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 1,⟨rfl,?_⟩,Bound.const _ ?_ _⟩
    · intro x s hs hz ne
      have e : s = 1 := by have := mem_Icc.mp hs; omega
      subst s
      exact (ne (funext fun i => (pow_one _).symm.trans (hz i))).elim
    rw [norm_one,pow_one]
    exact price_one L
  | succ r h ih =>
    obtain ⟨f,g,b⟩ := ih (by omega)
    exact extend_grid h g b hr

theorem interpolate_all (lp : 0 < L) :
    ∃ f, Exact L L f ∧ Bound (2*L^2) (price L ^ L) f := by
  obtain ⟨f,h,a⟩ := interpolate_up_to lp le_rfl
  have e : budget L = 2*L^2 := by unfold budget; ring
  exact ⟨f,h,e ▸ a⟩

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The multiplicity bound forces at least half of the disjoint samples to detect a nontrivial ratio. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {m L r : ℕ}

def samples (p : Fin (2*m) × Fin L ↪ B) (z : B → ℂ) (i : Fin (2*m)) (j : Fin L) :=
  z (p (i,j))

def Light (k : ℕ) (w : B → ℂ) : Prop :=
  ∀ a, (univ.filter (fun b => w b = w a)).card ≤ k

def flat (p : Fin (2*m) × Fin L ↪ B) (w : B → ℂ) (a : B) (σ : Equiv.Perm B) :=
  univ.filter (fun i => samples p (based w a σ) i = 1)

omit [Fintype B] in
theorem ratio_eq (w : B → ℂ) (u : UnitTuple w) (a b : B) (h : w b * conj (w a) = 1) :
    w b = w a := by
  have e := shift (u a) (w b)
  rw [h,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)

theorem flat_card (p : Fin (2*m) × Fin L ↪ B) (w : B → ℂ) (u : UnitTuple w)
    (a : B) (σ : Equiv.Perm B) (q : Light (m*L) w) (lp : 0 < L) :
    (flat p w a σ).card ≤ m := by
  let F := flat p w a σ
  let S := univ.filter (fun b => w b = w a)
  let pick : ↥F × Fin L → ↥S := fun t =>
    ⟨σ (p (t.1.val,t.2)), mem_filter.mpr ⟨mem_univ _,ratio_eq w u a _
      (congrFun (mem_filter.mp t.1.property).2 t.2)⟩⟩
  have inj : Function.Injective pick := by
    intro t v h
    have e : (t.1.val,t.2) = (v.1.val,v.2) :=
      p.injective (σ.injective (congrArg Subtype.val h))
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (Subtype.ext e₁) e₂
  have k := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at k
  exact Nat.le_of_mul_le_mul_right (k.trans (q a)) lp

omit [Fintype B] in
theorem samples_grid (p : Fin (2*m) × Fin L ↪ B) (w : B → ℂ) (a : B) (σ : Equiv.Perm B)
    (i : Fin (2*m)) (h : ∀ b, (w b)^r = (w a)^r) (u : UnitTuple w) :
    Grid r (samples p (based w a σ) i) := by
  intro j
  rw [samples,based,mul_pow,h,← map_pow]
  exact self (by rw [norm_pow,u a,one_pow])

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Bounds on contractions and exponential suppression amplified by independent blocks of positions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {m L r n : ℕ} {β ε : ℝ}

theorem many_small (g : Fin (2*m) → ℂ) (S : Finset (Fin (2*m))) (s : S.card ≤ m)
    (b : 0 ≤ β) (u : 0 ≤ ε) (t : ε ≤ 1)
    (v : ∀ i, ‖g i‖ ≤ β) (w : ∀ i ∉ S, ‖g i‖ ≤ β * ε) :
    ‖∏ i, g i‖ ≤ β ^ (2*m) * ε ^ m := by
  have c : m ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  rw [norm_prod,← prod_mul_prod_compl S]
  have l : ∏ i ∈ S, ‖g i‖ ≤ β^S.card :=
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => v i)).trans_eq (prod_const _)
  have h : ∏ i ∈ Sᶜ, ‖g i‖ ≤ (β*ε)^Sᶜ.card :=
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => w i (mem_compl.mp hi))).trans_eq (prod_const _)
  refine (mul_le_mul l h (by positivity) (by positivity)).trans ?_
  rw [mul_pow,← mul_assoc,← pow_add,card_add_card_compl,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u t c) (by positivity)

omit [Fintype B] in
theorem close_based (z w : B → ℂ) (v : InDisk z) (u : UnitTuple w)
    (e : ∀ j, ‖z j - w j‖ ≤ ε) (a : B) (σ : Equiv.Perm B) :
    ∀ i, ‖based z a σ i - based w a σ i‖ ≤ 2*ε := by
  intro i
  unfold based
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z (σ i) * conj (w a)) _).trans ?_
  rw [← mul_sub,← sub_mul,← map_sub,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,
    u a,mul_one,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (v _)).trans (e _)) (e _)

omit [Fintype B] in
theorem based_disk (z : B → ℂ) (v : InDisk z) (a : B) (σ : Equiv.Perm B) :
    InDisk (based z a σ) := by
  intro i
  rw [based,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (v _)).trans (v _)

def test (p : Fin (2*m) × Fin L ↪ B) (f : (Fin L → ℂ) → ℂ) (z : B → ℂ) :=
  ∏ i, f (samples p z i)

theorem test_degree (p : Fin (2*m) × Fin L ↪ B) {f : (Fin L → ℂ) → ℂ}
    (b : Bound n β f) : HolWord (n*(2*m)) (test p f) := by
  have h := HolWord.prod univ (fun i z => f (samples p z i))
    (fun i _ => b.cost (fun j => p (i,j)))
  rw [card_univ,Fintype.card_fin] at h
  exact h

omit [Fintype B] in
theorem test_size (p : Fin (2*m) × Fin L ↪ B) {f : (Fin L → ℂ) → ℂ}
    (b : Bound n β f) (z : B → ℂ) (v : InDisk z) : ‖test p f z‖ ≤ β^(2*m) := by
  rw [test,norm_prod]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => b.size (samples p z i) (fun j => v _))).trans_eq (by
      rw [prod_const,card_univ,Fintype.card_fin])

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Evaluate on a contraction whose eigenvalues are close to one rotated grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {m L r n : ℕ} {β ε : ℝ}

theorem test_small (p : Fin (2*m) × Fin L ↪ B) {f : (Fin L → ℂ) → ℂ}
    (b : Bound n β f) (h : Exact L L f) (z w : B → ℂ)
    (v : InDisk z) (u : UnitTuple w) (e : ∀ j, ‖z j - w j‖ ≤ ε)
    (ep : 0 ≤ ε) (et : 2*ε ≤ 1) (hr : r ∈ Icc 1 L)
    (o : ∀ i j, (w i)^r = (w j)^r) (q : Light (m*L) w) (a : B) (σ : Equiv.Perm B) :
    ‖test p f (based z a σ)‖ ≤ β^(2*m)*(2*ε)^m := by
  have lp : 0 < L := (mem_Icc.mp hr).1.trans (mem_Icc.mp hr).2
  have vu (i) : InDisk (samples p (based z a σ) i) := fun j => based_disk z v a σ _
  refine many_small (fun i => f (samples p (based z a σ) i)) (flat p w a σ)
    (flat_card p w u a σ q lp) b.nonneg (by positivity) et (fun i => b.size _ (vu i)) ?_
  intro i hi
  have ne : samples p (based w a σ) i ≠ 1 := fun k => hi (mem_filter.mpr ⟨mem_univ _,k⟩)
  have g := samples_grid p w a σ i (fun j => o j a) u
  have bound := b.step _ _ (vu i) (g.unit (mem_Icc.mp hr).1).inDisk (2*ε) (by positivity)
    (fun j => close_based z w v u e a σ (p (i,j)))
  rw [h.2 _ r hr g ne,sub_zero] at bound
  exact bound

omit [Fintype B] in
theorem test_one (p : Fin (2*m) × Fin L ↪ B) {f : (Fin L → ℂ) → ℂ}
    (h : Exact L L f) (a : B) (σ : Equiv.Perm B) : test p f (based 1 a σ) = 1 := by
  apply prod_eq_one
  intro i _
  have s : samples p (based 1 a σ) i = 1 := by ext1; simp [samples,based]
  rw [s,h.1]

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Average over the reference position independently of the permutation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] [DecidableEq B] {m L n : ℕ} {β ε : ℝ}

def mean (g : B → Equiv.Perm B → ℂ) :=
  (Fintype.card B : ℂ)⁻¹ * (Fintype.card (Equiv.Perm B) : ℂ)⁻¹ * ∑ a, ∑ σ, g a σ

theorem mean_one [Nonempty B] (g : B → Equiv.Perm B → ℂ) (h : ∀ a σ, g a σ = 1) :
    mean g = 1 := by
  have e := Fintype.card_pos (α:=B)
  have d := Fintype.card_pos (α:=Equiv.Perm B)
  simp only [mean,h,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have a : (Fintype.card B:ℂ) ≠ 0 := by exact_mod_cast e.ne'
  have b : (Fintype.card (Equiv.Perm B):ℂ) ≠ 0 := by exact_mod_cast d.ne'
  field_simp

theorem mean_bound [Nonempty B] (g : B → Equiv.Perm B → ℂ) (h : ∀ a σ, ‖g a σ‖ ≤ β) :
    |(mean g).re| ≤ β := by
  have e := Fintype.card_pos (α:=B)
  have d := Fintype.card_pos (α:=Equiv.Perm B)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mean,norm_mul,norm_mul,norm_inv,norm_inv,Complex.norm_natCast,Complex.norm_natCast,
    mul_assoc,inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_left_comm]
  have w (a : B) : ‖∑ σ, g a σ‖ ≤ Fintype.card (Equiv.Perm B)*β :=
    (norm_sum_le_of_le _ (fun σ _ => h a σ)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  exact (norm_sum_le_of_le _ (fun a _ => w a)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

def detector (p : Fin (2*m) × Fin L ↪ B) (f : (Fin L → ℂ) → ℂ) (z : B → ℂ) : ℝ :=
  (mean (fun a σ => test p f (based z a σ))).re

def cost (L m : ℕ) := 8*L^2*m

theorem detector_degree {I : Type} {W : Submodule ℝ (I → ℝ)} {z : I → B → ℂ}
    (p : Fin (2*m) × Fin L ↪ B) {f : (Fin L → ℂ) → ℂ}
    (b : Bound (2*L^2) β f) (v : Ordinary W z) :
    (fun i => detector p f (z i)) ∈ W^(cost L m) := by
  have eq : cost L m = 2*L^2*(2*m)+2*L^2*(2*m) := by unfold cost; ring
  rw [eq]
  exact ((v.based_degree (test_degree p b)).scale _).re

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A uniform polynomial for all first return orders up to L on the closed disk. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] [Nonempty B]

theorem detector_exists {L m : ℕ} (p : Fin (2*m) × Fin L ↪ B) (lp : 0 < L) :
    ∃ F : (B → ℂ) → ℝ, F 1 = 1 ∧
      (∀ {I : Type} {W : Submodule ℝ (I → ℝ)} {z : I → B → ℂ},
        Ordinary W z → (fun i => F (z i)) ∈ W^(8*L^2*m)) ∧
      (∀ z, InDisk z → |F z| ≤ (price L ^ L)^(2*m)) ∧
      (∀ z w, InDisk z → UnitTuple w → Light (m*L) w →
        ∀ r ∈ Icc 1 L, (∀ i j, (w i)^r = (w j)^r) →
        ∀ ε : ℝ, 0 ≤ ε → 2*ε ≤ 1 → (∀ j, ‖z j - w j‖ ≤ ε) →
          |F z| ≤ (price L ^ L)^(2*m)*(2*ε)^m) := by
  obtain ⟨f,h,b⟩ := interpolate_all lp
  refine ⟨detector p f,?_,?_,?_,?_⟩
  · unfold detector
    rw [mean_one _ (test_one p h)]
    exact Complex.one_re
  · intro I W z v
    exact detector_degree p b v
  · intro z v
    exact mean_bound _ (fun a σ => test_size p b _ (based_disk z v a σ))
  intro z w v u q r hr o ε ep et e
  exact mean_bound _ (test_small p b h z w v u e ep et hr o q)

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Rounded multiplicities from traces, allowing the exceptional half-order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {r : ℕ} {δ : ℝ}

def fibre (w : B → ℂ) (a : B) := univ.filter (fun b => w b = w a)

theorem mass_identity (w : B → ℂ) (v : UnitTuple w) (a : B)
    (o : ∀ b, (w b)^r = (w a)^r) :
    (∑ j ∈ range r, (∑ b, (w b)^j) * conj (w a)^j) =
    ((fibre w a).card:ℂ)*r := by
  simp_rw [sum_mul,← mul_pow]
  rw [sum_comm]
  have e (b : B) : ∑ j ∈ range r, (w b * conj (w a))^j =
      if w b = w a then (r:ℂ) else 0 := by
    split_ifs with h
    · simp [h,self (v a)]
    exact geom_zero (by rw [mul_pow,o b,← map_pow]; exact self (by rw [norm_pow,v a,one_pow]))
      (fun k => h (ratio_eq w v a b k))
  simp_rw [e]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem crude (w : B → ℂ) (v : UnitTuple w) (j : ℕ) :
    ‖∑ b, (w b)^j‖ ≤ Fintype.card B := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,v _]

def halfFree (r : ℕ) (δ : ℝ) (w : B → ℂ) : Prop :=
  ∀ j : ℕ, 0 < j → j < r → 2*j ≠ r → ‖∑ b, (w b)^j‖ ≤ δ

theorem mass_bound (w : B → ℂ) (v : UnitTuple w) (a : B)
    (o : ∀ b, (w b)^r = (w a)^r) (d : 0 ≤ δ) (h : halfFree r δ w) :
    ((fibre w a).card:ℝ)*r ≤ 2*(Fintype.card B:ℝ)+(r:ℝ)*δ := by
  let n : ℝ := Fintype.card B
  have np : 0 ≤ n := by unfold n; positivity
  have e (j : ℕ) (hj : j ∈ range r) :
      ‖(∑ b, (w b)^j) * conj (w a)^j‖ ≤
        ((if j = 0 then n else 0) + (if j = r/2 then n else 0)) + δ := by
    rw [norm_mul,norm_pow,Complex.norm_conj,v a,one_pow,mul_one]
    have b := crude w v j
    change _ ≤ n at b
    have jh := mem_range.mp hj
    split_ifs with h₁ h₂
    · linarith
    · linarith
    · linarith
    simp only [zero_add]
    exact h j (by omega) jh (by omega)
  have m := (norm_sum_le _ _).trans (sum_le_sum e)
  rw [mass_identity w v a o,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',sum_const,card_range,
    nsmul_eq_mul] at m
  change _ ≤ 2*n+_
  split_ifs at m <;> linarith

theorem light_of_moments {k : ℕ} (w : B → ℂ) (v : UnitTuple w)
    (o : ∀ b a, (w b)^r = (w a)^r) (d : 0 ≤ δ) (h : halfFree r δ w)
    (rp : 0 < r) (room : 2*(Fintype.card B:ℝ)+(r:ℝ)*δ ≤ (k:ℝ)*r) :
    Light k w := by
  intro a
  have m := (mass_bound w v a (fun b => o b a) d h).trans room
  have rR : 0 < (r:ℝ) := by exact_mod_cast rp
  change (fibre w a).card ≤ k
  exact_mod_cast (le_of_mul_le_mul_right m rR)

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Round an approximate scalar power by a finite geometric sum, with no loss in the error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {r : ℕ} {ξ t : ℂ}

theorem root_exists (a : ‖ξ‖ = 1) (p : 0 < r) :
    ∃ t : ℂ, t^r = ξ ∧ ‖t‖ = 1 := by
  let t := Complex.exp (Complex.log ξ / (r:ℂ))
  have np : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have h : t^r = ξ := by
    rw [show t = Complex.exp (Complex.log ξ / (r:ℂ)) from rfl,← Complex.exp_nat_mul,mul_div_cancel₀ _ np,Complex.exp_log]
    exact norm_pos_iff.mp (by rw [a]; norm_num)
  refine ⟨t,h,?_⟩
  rw [← h,norm_pow] at a
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp (a.trans (one_pow r).symm)

theorem sum_axes (p : 0 < r) (x t : ℂ) :
    ∑ k ∈ range r, ∑ j ∈ range r, (x * conj (t * Disc.phase r k))^j = (r:ℂ) := by
  rw [sum_comm]
  have h (j) (hj : j ∈ range r) :
      ∑ k ∈ range r, (x * conj (t * Disc.phase r k))^j = if 0 = j then (r:ℂ) else 0 := by
    have e := Disc.phase_sum (i:=0) p (mem_range.mp hj)
    simp only [pow_zero,one_mul] at e
    simp only [map_mul,← mul_assoc,mul_pow,← map_pow,← mul_sum,e]
    split_ifs with u
    · rw [← u,pow_zero,pow_zero,map_one,one_mul,one_mul]
    exact mul_zero _
  rw [sum_congr rfl h]
  simp [p]

theorem hit (p : 0 < r) (x t : ℂ) :
    ∃ k ∈ range r, 1 ≤ ‖∑ j ∈ range r, (x * conj (t * Disc.phase r k))^j‖ := by
  by_contra! h
  have e := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr p.ne') h
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at e
  have k := (norm_sum_le _ _).trans_lt e
  rw [sum_axes p x t,Complex.norm_natCast] at k
  exact k.false

theorem rounded (a : ‖ξ‖ = 1) (p : 0 < r) (x : ℂ) :
    ∃ w : ℂ, w^r = ξ ∧ ‖w‖ = 1 ∧ ‖x-w‖ ≤ ‖x^r-ξ‖ := by
  obtain ⟨t,h,u⟩ := root_exists a p
  obtain ⟨k,_,g⟩ := hit p x t
  let w := t * Disc.phase r k
  have e : w^r = ξ := by
    unfold w Disc.phase
    rw [mul_pow,h,pow_right_comm,(Disc.primitive p).pow_eq_one,one_pow,mul_one]
  have v : ‖w‖ = 1 := by rw [show w = t * Disc.phase r k from rfl,norm_mul,u,
    Disc.phase_norm p,one_mul]
  refine ⟨w,e,v,?_⟩
  rw [← shift v x,← shift a (x^r)]
  refine (le_mul_of_one_le_left (norm_nonneg _) g).trans_eq ?_
  change ‖∑ j ∈ range r, (x * conj w)^j‖ * _ = _
  rw [← norm_mul,geom_sum_mul,mul_pow,← map_pow,e]

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Use only ordinary power sums, a first return to scalars, and the half-free trace estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Disk
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] {r : ℕ} {ε δ : ℝ}

theorem transfer (z w : B → ℂ) (v : InDisk z) (u : UnitTuple w)
    (q : halfFree r δ z) (h : ∀ i, ‖z i - w i‖ ≤ ε) :
    halfFree r (δ + Fintype.card B*(r*ε)) w := by
  intro j jp jr jh
  have t (i : B) (_ : i ∈ univ) : ‖w i ^ j - z i ^ j‖ ≤ (r:ℝ)*ε := by
    rw [norm_sub_rev]
    exact (powers_lip (v i) (u i).le j).trans
      (mul_le_mul (Nat.cast_le.mpr jr.le) (h i) (norm_nonneg _) (by positivity))
  have a := norm_sum_le_of_le _ t
  rw [sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib] at a
  exact (norm_le_norm_sub_add _ (∑ i, z i ^ j)).trans
    ((add_le_add a (q j jp jr jh)).trans_eq (add_comm _ _))

variable [Nonempty B]

theorem filter_exists {L m : ℕ} (p : Fin (2*m) × Fin L ↪ B) (lp : 0 < L) :
    ∃ F : (B → ℂ) → ℝ, F 1 = 1 ∧
      (∀ {I : Type} {W : Submodule ℝ (I → ℝ)} {z : I → B → ℂ},
        Ordinary W z → (fun i => F (z i)) ∈ W^(8*L^2*m)) ∧
      (∀ z, InDisk z → |F z| ≤ (price L ^ L)^(2*m)) ∧
      (∀ z, InDisk z → ∀ r ∈ Icc 1 L, ∀ (ξ : ℂ), ‖ξ‖ = 1 →
        ∀ ε δ : ℝ, 0 ≤ ε → 2*ε ≤ 1 → 0 ≤ δ →
        (∀ j, ‖z j ^ r - ξ‖ ≤ ε) → halfFree r δ z →
        2*(Fintype.card B:ℝ)+r*(δ+Fintype.card B*(r*ε)) ≤ (m:ℝ)*L*r →
          |F z| ≤ (price L ^ L)^(2*m)*(2*ε)^m) := by
  obtain ⟨F,t,h,b,k⟩ := detector_exists p lp
  refine ⟨F,t,h,b,?_⟩
  intro z v r hr ξ a ε δ ep et d s q room
  have rp : 0 < r := (mem_Icc.mp hr).1
  choose w wo wu we using fun j => rounded a rp (z j)
  have close (j) : ‖z j-w j‖ ≤ ε := (we j).trans (s j)
  have o (i j) : (w i)^r = (w j)^r := (wo i).trans (wo j).symm
  have light := light_of_moments (k:=m*L) w wu o (by positivity)
    (transfer z w v wu q close) rp (by rwa [Nat.cast_mul])
  exact k z w v wu light r hr o ε ep et close

end Disk
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Remove one eigenline using any dual vector. No normality is required. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] {T : End ℂ V}
  {v : V} {φ : V →ₗ[ℂ] ℂ} {μ : ℂ}

def discard (v : V) (φ : V →ₗ[ℂ] ℂ) (h : φ v = 1) : V →ₗ[ℂ] LinearMap.ker φ :=
  (LinearMap.id - φ.smulRight v).codRestrict _ (by
    intro x
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
      map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self])

def reduced (v : V) (φ : V →ₗ[ℂ] ℂ) (h : φ v = 1) (T : End ℂ V) :
    End ℂ (LinearMap.ker φ) :=
  (discard v φ h).comp (T.comp (LinearMap.ker φ).subtype)

theorem discard_coe (h : φ v = 1) (x : V) :
    (discard v φ h x : V) = x - φ x • v := rfl

theorem discard_on (h : φ v = 1) (x : LinearMap.ker φ) :
    discard v φ h x.val = x := by
  apply Subtype.ext
  rw [discard_coe,LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

theorem discard_vanish (h : φ v = 1) : discard v φ h v = 0 := by
  apply Subtype.ext
  rw [discard_coe,h,one_smul,sub_self]
  rfl

theorem passes (h : φ v = 1) (a : T v = μ • v) (x : V) :
    reduced v φ h T (discard v φ h x) = discard v φ h (T x) := by
  change discard v φ h (T (discard v φ h x).val) = _
  rw [discard_coe,map_sub,map_smul,a,map_sub,map_smul,map_smul,discard_vanish,
    smul_zero,smul_zero,sub_zero]

theorem passes_pow (h : φ v = 1) (a : T v = μ • v) (j : ℕ) :
    (reduced v φ h T)^j = ((discard v φ h).comp (T^j)).comp (LinearMap.ker φ).subtype := by
  ext1 x
  change _ = discard v φ h ((T^j) x.val)
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self,discard_on]
  | succ j ih =>
    rw [pow_succ',pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,ih,passes h a]

theorem eigen_pow (a : T v = μ • v) (j : ℕ) : (T^j) v = μ^j • v := by
  induction j with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_smul]
  | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,a,smul_smul,pow_succ]

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The remaining eigenvalues lift through the invariant line. Compute the trace of all powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] {T : End ℂ V}
  {v : V} {φ : V →ₗ[ℂ] ℂ} {μ : ℂ}

theorem lift_value (h : φ v = 1) (a : T v = μ • v) {ζ : ℂ}
    (k : (reduced v φ h T).HasEigenvalue ζ) : T.HasEigenvalue ζ := by
  obtain ⟨x,b⟩ := k.exists_hasEigenvector
  have xne : x ≠ 0 := b.2
  have ve : v ≠ 0 := fun u => by simp [u] at h
  by_cases d : ζ = μ
  · subst ζ
    exact End.hasEigenvalue_of_hasEigenvector
      (show T.HasEigenvector μ v from ⟨End.mem_eigenspace_iff.mpr a,ve⟩)
  let y := T x.val - μ • x.val
  have eq : discard v φ h (T x.val) = ζ • x := b.apply_eq_smul
  have pass : T x.val - φ (T x.val) • v = ζ • x.val := congrArg Subtype.val eq
  have nz : y ≠ 0 := by
    intro yz
    have c := congrArg (discard v φ h) yz
    rw [show y = T x.val - μ • x.val from rfl,map_sub,map_smul,eq,discard_on,map_zero,
      ← sub_smul] at c
    exact (smul_ne_zero (sub_ne_zero.mpr d) xne) c
  refine End.hasEigenvalue_of_hasEigenvector (show T.HasEigenvector ζ y from
    ⟨End.mem_eigenspace_iff.mpr ?_,nz⟩)
  have e := congrArg T pass
  rw [map_sub,map_smul,a,map_smul,smul_comm (φ _) μ] at e
  unfold y
  rw [map_sub,map_smul,smul_sub,← e,smul_comm ζ μ]
  calc
    _ = T (T x.val) - μ • (ζ • x.val + φ (T x.val) • v) := by rw [← sub_eq_iff_eq_add.mp pass]
    _ = _ := by rw [smul_add]; abel

variable [FiniteDimensional ℂ V]

theorem trace_step (h : φ v = 1) (a : T v = μ • v) (j : ℕ) :
    LinearMap.trace ℂ V (T^j) =
      μ^j + LinearMap.trace ℂ (LinearMap.ker φ) ((reduced v φ h T)^j) := by
  have e : (LinearMap.ker φ).subtype.comp ((discard v φ h).comp (T^j)) =
      T^j - (φ.comp (T^j)).smulRight v := by ext1; rfl
  rw [passes_pow h a j,← LinearMap.trace_comp_comm',e,map_sub,
    LinearMap.trace_smulRight,LinearMap.comp_apply,eigen_pow a,map_smul,h,smul_eq_mul,mul_one]
  ring

theorem rank_step (h : φ v = 1) (a : T v = μ • v) :
    finrank ℂ V = finrank ℂ (LinearMap.ker φ) + 1 := by
  have k := trace_step h a 0
  rw [pow_zero,pow_zero,pow_zero,LinearMap.trace_one,LinearMap.trace_one,add_comm (1:ℂ)] at k
  exact_mod_cast k

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A list of eigenvalues giving all the power sums of a general complex endomorphism. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

structure Lists (T : End ℂ V) {n : ℕ} (z : Fin n → ℂ) : Prop where
  spectrum : ∀ j, T.HasEigenvalue (z j)
  power : ∀ k : ℕ, ∑ j, (z j)^k = LinearMap.trace ℂ V (T^k)

theorem lists_of_rank {n : ℕ} (T : End ℂ V) (r : finrank ℂ V = n) :
    ∃ z : Fin n → ℂ, Lists T z := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := by
      rcases subsingleton_or_nontrivial V with g|g
      · exact g
      have h : 0 < finrank ℂ V := Module.finrank_pos_iff.mpr g
      omega
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,?_⟩
    intro k
    rw [show T^k = 0 from Subsingleton.elim _ _,map_zero]
    simp
  | succ n ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < finrank ℂ V by omega)
    obtain ⟨μ,b⟩ := T.exists_eigenvalue
    obtain ⟨v,k⟩ := b.exists_hasEigenvector
    obtain ⟨φ,h⟩ := Module.Projective.exists_dual_eq_one ℂ k.2
    have a := k.apply_eq_smul
    have m : finrank ℂ (LinearMap.ker φ) = n := by have := rank_step h a; omega
    obtain ⟨w,u⟩ := ih (reduced v φ h T) m
    let z : Fin (n+1) → ℂ := Fin.cons μ w
    refine ⟨z,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [z,Fin.cons_zero] using b
      simpa only [z,Fin.cons_succ] using lift_value h a (u.spectrum i)
    intro j
    rw [Fin.sum_univ_succ,trace_step h a,← u.power]
    simp only [z,Fin.cons_zero,Fin.cons_succ]

theorem exists_list (T : End ℂ V) :
    ∃ z : Fin (finrank ℂ V) → ℂ, Lists T z := lists_of_rank T rfl

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Read the closed-disk and approximate scalar hypotheses from operator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {T : End ℂ V} {n : ℕ} {z : Fin n → ℂ}

def Contracts (T : End ℂ V) : Prop := ∀ x, ‖T x‖ ≤ ‖x‖

def Returns (T : End ℂ V) (r : ℕ) (ξ : ℂ) (ε : ℝ) : Prop :=
  ∀ x, ‖(T^r) x - ξ • x‖ ≤ ε * ‖x‖

theorem Lists.disk (h : Lists T z) (v : Contracts T) : Disk.InDisk z := by
  intro j
  obtain ⟨x,b⟩ := (h.spectrum j).exists_hasEigenvector
  have k := v x
  rw [b.apply_eq_smul,norm_smul] at k
  exact le_of_mul_le_mul_right (k.trans_eq (one_mul _).symm) (norm_pos_iff.mpr b.2)

theorem Lists.close (h : Lists T z) {r : ℕ} {ξ : ℂ} {ε : ℝ} (p : Returns T r ξ ε) :
    ∀ j, ‖(z j)^r-ξ‖ ≤ ε := by
  intro j
  obtain ⟨x,b⟩ := (h.spectrum j).exists_hasEigenvector
  have k := p x
  rw [eigen_pow b.apply_eq_smul,← sub_smul,norm_smul] at k
  exact le_of_mul_le_mul_right k (norm_pos_iff.mpr b.2)

theorem Lists.identity (h : Lists T z) (v : T = 1) : z = 1 := by
  ext1 j
  obtain ⟨x,b⟩ := (h.spectrum j).exists_hasEigenvector
  have k := b.apply_eq_smul
  rw [v,one_apply_eq_self] at k
  exact smul_left_injective ℂ (show x ≠ 0 from b.2) (k.symm.trans (one_smul ℂ x).symm)

def Quiet (T : End ℂ V) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < r → 2*j ≠ r → ‖LinearMap.trace ℂ V (T^j)‖ ≤ δ

theorem Lists.quiet (h : Lists T z) {r : ℕ} {δ : ℝ} (u : Quiet T r δ) :
    Disk.halfFree r δ z := by
  intro j jp jr h₁
  rw [h.power]
  exact u j jp jr h₁

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! One detector on the entire operator family. Its degree is measured in the original real row space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V I : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] {W : Submodule ℝ (I → ℝ)} {m L : ℕ}

theorem detector_exists (x : I → End ℂ V)
    (one : (1 : I → ℝ) ∈ W)
    (power : ∀ j : ℕ, Degree W j (fun i => LinearMap.trace ℂ V ((x i)^j)))
    (v : ∀ i, Contracts (x i)) (lp : 0 < L) (count : 2*m*L ≤ finrank ℂ V) :
    ∃ F : I → ℝ, F ∈ W^(8*L^2*m) ∧ (∀ i, x i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ (Disk.price L ^ L)^(2*m)) ∧
      (∀ i, ∀ r ∈ Icc 1 L, ∀ (ξ : ℂ), ‖ξ‖ = 1 →
        ∀ ε δ : ℝ, 0 ≤ ε → 2*ε ≤ 1 → 0 ≤ δ →
        Returns (x i) r ξ ε → Quiet (x i) r δ →
        2*(finrank ℂ V:ℝ)+r*(δ+finrank ℂ V*(r*ε)) ≤ (m:ℝ)*L*r →
          |F i| ≤ (Disk.price L ^ L)^(2*m)*(2*ε)^m) := by
  have : NeZero (finrank ℂ V) := ⟨(Module.finrank_pos_iff.mpr (inferInstance : Nontrivial V)
    : 0 < finrank ℂ V).ne'⟩
  choose z h using fun i => exists_list (x i)
  have s : Disk.Ordinary W z := by
    refine ⟨one,?_⟩
    intro j
    simp_rw [(h _).power]
    exact power j
  obtain ⟨p⟩ : Nonempty (Fin (2*m) × Fin L ↪ Fin (finrank ℂ V)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using count)
  obtain ⟨f,a,c,b,k⟩ := Disk.filter_exists p lp
  refine ⟨fun i => f (z i),c s,?_,fun i => b _ ((h i).disk (v i)),?_⟩
  · intro i u
    exact (congrArg f ((h i).identity u)).trans a
  intro i r hr ξ d ε δ e t g close quiet budget
  exact k _ ((h i).disk (v i)) r hr ξ d ε δ e t g ((h i).close close)
    ((h i).quiet quiet) (by rwa [Fintype.card_fin])

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! An explicit bound on the size of the filter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {L m : ℕ}

theorem price_le (lp : 0 < L) : Disk.price L ≤ (48*(L:ℝ)^4)^L := by
  have e : Disk.price L = 1+2*(16*(L:ℝ)^4)^L := by
    rw [Disk.price,Disk.pointPrice,Nat.cast_pow,
      show 16*(L:ℝ)^4 = (L:ℝ)*(8*L^2)*(2*L) by ring,
      mul_pow ((L:ℝ)*(8*L^2)) (2*(L:ℝ)),mul_pow (L:ℝ) (8*L^2)]
    ring
  rw [e,show 48*(L:ℝ)^4 = 3*(16*(L:ℝ)^4) by ring,mul_pow (3:ℝ) (16*L^4)]
  have low : 1 ≤ (L:ℝ) := by exact_mod_cast lp
  have a : 1 ≤ (16*(L:ℝ)^4)^L :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ low))
  have b : (3:ℝ) ≤ 3^L := le_self_pow₀ (by norm_num) lp.ne'
  exact le_trans (by linarith : 1+2*(16*(L:ℝ)^4)^L ≤ 3*(16*(L:ℝ)^4)^L)
    (mul_le_mul_of_nonneg_right b (zero_le_one.trans a))

def size (L : ℕ) := (48*(L:ℝ)^4)^(2*L^2)

theorem size_le (lp : 0 < L) : (Disk.price L ^ L)^(2*m) ≤ size L ^ m := by
  have a : 0 ≤ Disk.price L := zero_le_one.trans (Disk.price_one L)
  refine (pow_le_pow_left₀ (pow_nonneg a _) (pow_le_pow_left₀ a (price_le lp) L) (2*m)).trans_eq ?_
  rw [size,← pow_mul,← pow_mul,← pow_mul]
  congr 1
  ring

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Bound the power of each small spectral error in terms of the degree. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Finset
open scoped ComplexConjugate Classical
namespace Sums
set_option maxHeartbeats 800000

open Module
variable {V I : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] {W : Submodule ℝ (I → ℝ)} {m L : ℕ}

theorem contraction_filter (x : I → End ℂ V)
    (one : (1 : I → ℝ) ∈ W)
    (power : ∀ j : ℕ, Degree W j (fun i => LinearMap.trace ℂ V ((x i)^j)))
    (v : ∀ i, Contracts (x i)) (lp : 0 < L) (count : 2*m*L ≤ finrank ℂ V) :
    ∃ F : I → ℝ, F ∈ W^(8*L^2*m) ∧ (∀ i, x i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ size L ^ m) ∧
      (∀ i, ∀ r ∈ Icc 1 L, ∀ (ξ : ℂ), ‖ξ‖ = 1 →
        ∀ ε δ : ℝ, 0 ≤ ε → 2*ε ≤ 1 → 0 ≤ δ →
        Returns (x i) r ξ ε → Quiet (x i) r δ →
        2*(finrank ℂ V:ℝ)+r*(δ+finrank ℂ V*(r*ε)) ≤ (m:ℝ)*L*r →
          |F i| ≤ (size L * (2*ε))^m) := by
  obtain ⟨F,w,a,b,k⟩ := detector_exists x one power v lp count
  refine ⟨F,w,a,fun i => (b i).trans (size_le lp),?_⟩
  intro i r hr ξ t ε δ e et d close quiet q
  rw [mul_pow]
  exact (k i r hr ξ t ε δ e et d close quiet q).trans
    (mul_le_mul_of_nonneg_right (size_le lp) (by positivity))

end Sums
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Complex scalars defined by an orthogonal complex structure. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : End ℝ V}

structure ComplexAxis (J : End ℝ V) : Prop where
  sq : J * J = -1
  iso : ∀ x : V, ‖J x‖ = ‖x‖
  perp : ∀ x : V, ⟪x,J x⟫ = 0

theorem module_exists (h : ComplexAxis J) :
    ∃ _ : NormedSpace ℂ V, IsScalarTower ℝ ℂ V ∧
      ∀ (z : ℂ) (x : V), z • x = z.re • x + z.im • J x := by
  let _ : Module ℂ V := Module.compHom V (Complex.liftAux J h.sq).toRingHom
  have act (z : ℂ) (x : V) : z • x = z.re • x + z.im • J x := by
    change Complex.liftAux J h.sq z x = _
    rw [Complex.liftAux_apply]
    rfl
  have key (z : ℂ) (x : V) : ‖z • x‖ = ‖z‖ * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [act,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h.perp,
        norm_smul, norm_smul,h.iso, mul_pow, mul_pow, mul_pow,
        Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply]
    ring
  let _ : NormedSpace ℂ V := { norm_smul_le := fun z x => (key z x).le }
  refine ⟨inferInstance, ?_, act⟩
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  rw [act, Complex.coe_algebraMap,Complex.ofReal_re,Complex.ofReal_im, zero_smul, add_zero]

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The two real trace coordinates of a complex-linear map. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]

theorem trace_re (A : End ℂ V) :
    LinearMap.trace ℝ V (A.restrictScalars ℝ) = 2*(LinearMap.trace ℂ V A).re := by
  let b := finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),
      LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,Matrix.trace,
      Fintype.sum_prod_type, Fin.sum_univ_two,Complex.re_sum]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply,
    Basis.smulTower_apply,Basis.smulTower_repr, Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one, one_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul,Complex.coe_basisOneI_repr,Complex.I_mul_im]
  ring

theorem trace_im (A : End ℂ V) :
    LinearMap.trace ℝ V ((Complex.I • A).restrictScalars ℝ) = -2*(LinearMap.trace ℂ V A).im := by
  rw [trace_re,map_smul,smul_eq_mul,Complex.I_mul_re]
  ring

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Lift a real endomorphism commuting with the complex structure. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedSpace ℂ V] {J : End ℝ V}

def Acts (J : End ℝ V) : Prop :=
  ∀ (z : ℂ) (x : V), z • x = z.re • x + z.im • J x

theorem lift (h : Acts J) (A : End ℝ V) (a : ∀ x, A (J x) = J (A x)) :
    ∃ B : End ℂ V, ∀ x, B x = A x := by
  refine ⟨{ toFun := A, map_add' := map_add A, map_smul' := ?_ },fun _ => rfl⟩
  intro z x
  change A (z • x) = z • A x
  rw [h z x,map_add,map_smul,map_smul,a,h z (A x)]

variable {A : End ℝ V} {B : End ℂ V}

theorem pow_lift (a : ∀ x, B x = A x) (k : ℕ) (x : V) : (B^k) x = (A^k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ', mul_apply_eq_comp,mul_apply_eq_comp,ih,a]

variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

theorem lifted_traces (h : Acts J) (a : ∀ x, B x = A x) (k : ℕ) :
    LinearMap.trace ℝ V (A^k) = 2*(LinearMap.trace ℂ V (B^k)).re ∧
    LinearMap.trace ℝ V (J * A^k) = -2*(LinearMap.trace ℂ V (B^k)).im := by
  have q : (B^k).restrictScalars ℝ = A^k := LinearMap.ext (pow_lift a k)
  have u : (Complex.I • (B^k)).restrictScalars ℝ = J * A^k := by
    ext x
    change Complex.I • ((B^k) x) = J ((A^k) x)
    rw [h,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_add,pow_lift a]
  exact ⟨q ▸ trace_re (B^k),u ▸ trace_im (B^k)⟩

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Polynomial degree and small power sums from the two real trace coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] {J : End ℝ V}
  {I : Type} {W : Submodule ℝ (I → ℝ)} {A : I → End ℝ V} {B : I → End ℂ V}

theorem degree (h : Acts J) (a : ∀ i x, B i x = A i x)
    (p : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (A i^j)) ∈ W^j)
    (q : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (J * A i^j)) ∈ W^j) (j : ℕ) :
    Degree W j (fun i => LinearMap.trace ℂ V (B i^j)) := by
  constructor
  · convert (W^j).smul_mem (1/2:ℝ) (p j) using 1
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,(lifted_traces h (a i) j).1]
    ring
  · convert (W^j).smul_mem (-1/2:ℝ) (q j) using 1
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,(lifted_traces h (a i) j).2]
    ring

theorem quiet {X : End ℝ V} {Y : End ℂ V} (h : Acts J) (a : ∀ x, Y x = X x)
    {r : ℕ} {δ : ℝ}
    (small : ∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
      |LinearMap.trace ℝ V (X^j)| ≤ δ ∧ |LinearMap.trace ℝ V (J * X^j)| ≤ δ) :
    Sums.Quiet Y r δ := by
  intro j jp jr hj
  rcases small j jp jr hj with ⟨p,q⟩
  rw [(lifted_traces h a j).1,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at p
  rw [(lifted_traces h a j).2,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A finite scalar order test stated entirely in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {J : End ℝ V} {I : Type} {W : Submodule ℝ (I → ℝ)}
  {m L : ℕ}

theorem axis_filter (hj : ComplexAxis J) (X : I → End ℝ V)
    (one : (1 : I → ℝ) ∈ W)
    (p : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (X i^j)) ∈ W^j)
    (q : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (J * X i^j)) ∈ W^j)
    (c : ∀ i x, X i (J x) = J (X i x)) (u : ∀ i x, ‖X i x‖ ≤ ‖x‖)
    (lp : 0 < L) (count : 4*m*L ≤ finrank ℝ V) :
    ∃ F : I → ℝ, F ∈ W^(8*L^2*m) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ Sums.size L ^ m) ∧
      (∀ i, ∀ r ∈ Finset.Icc 1 L, ∀ ξ : ℂ, ‖ξ‖ = 1 →
        ∀ ε δ : ℝ, 0 ≤ ε → 2*ε ≤ 1 → 0 ≤ δ →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ ε * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ) →
        2*(finrank ℝ V:ℝ)+r*(δ+finrank ℝ V*(r*ε)) ≤ (m:ℝ)*L*r →
          |F i| ≤ (Sums.size L * (2*ε))^m) := by
  obtain ⟨sc,tow,a⟩ := module_exists hj
  have act : Acts J := a
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have eq := finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at eq
  choose Y y using fun i => lift act (X i) (c i)
  have co : 2*m*L ≤ finrank ℂ V := by
    rw [show 4*m*L = 2*(2*m*L) by ring] at count
    omega
  have ctr (i : I) : Sums.Contracts (Y i) := by
    intro x
    rw [y]
    exact u i x
  obtain ⟨F,s,f,b,k⟩ := Sums.contraction_filter Y one (degree act y p q) ctr lp co
  refine ⟨F,s,?_,b,?_⟩
  · intro i e
    apply f
    ext x
    rw [y,e]
    rfl
  intro i r hr ξ d ε δ e t g close small budget
  apply k i r hr ξ d ε δ e t g _ (quiet act (y i) small)
  · have le : (finrank ℂ V:ℝ) ≤ (finrank ℝ V:ℝ) := by exact_mod_cast (by omega : finrank ℂ V ≤ finrank ℝ V)
    exact le_trans (by gcongr) budget
  intro x
  rw [pow_lift (y i),act ξ]
  exact close x

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Complexification of a real inner product space with the Hilbert norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Twice (V : Type) := WithLp 2 (V × V)

def exchange (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    End ℝ (Twice V) where
  toFun x := WithLp.toLp 2 (-x.snd,x.fst)
  map_add' x y := by
    change WithLp.toLp 2 (-(x.snd+y.snd),x.fst+y.fst) = _
    rw [neg_add]
    rfl
  map_smul' a x := by
    change WithLp.toLp 2 (-(a • x.snd),a • x.fst) = _
    rw [←smul_neg]
    rfl

theorem exchange_axis : ComplexAxis (exchange V) := by
  constructor
  · apply LinearMap.ext
    intro x
    change WithLp.toLp 2 (-x.fst,-x.snd) = -x
    rfl
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖-x.snd‖^2 + ‖x.fst‖^2 = _
    rw [norm_neg,add_comm]
  intro x
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst,-x.snd⟫ + ⟪x.snd,x.fst⟫ = 0
  rw [inner_neg_right,real_inner_comm,neg_add_cancel]

def twice (A : End ℝ V) : End ℝ (Twice V) :=
  (WithLp.linearEquiv 2 ℝ (V × V)).symm.conj (A.prodMap A)

theorem twice_apply (A : End ℝ V) (x : Twice V) :
    twice A x = WithLp.toLp 2 (A x.fst, A x.snd) := rfl

theorem twice_swap (A : End ℝ V) (x : Twice V) :
    twice A (exchange V x) = exchange V (twice A x) := by
  change WithLp.toLp 2 (A (-x.snd),A x.fst) = _
  rw [map_neg]
  rfl

theorem twice_mul (A B : End ℝ V) : twice (A * B) = twice A * twice B := rfl

theorem twice_one : twice (1 : End ℝ V) = 1 := rfl

theorem twice_pow (A : End ℝ V) (j : ℕ) : (twice A)^j = twice (A^j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ,pow_succ,ih,twice_mul]

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Dimension and trace of the doubled action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem twice_dim : finrank ℝ (Twice V) = 2*finrank ℝ V := by
  rw [(WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, Module.finrank_prod, two_mul]

theorem twice_trace (A : End ℝ V) :
    LinearMap.trace ℝ (Twice V) (twice A) = 2*LinearMap.trace ℝ V A := by
  rw [twice,LinearMap.trace_conj',LinearMap.trace_prodMap',two_mul]

omit [FiniteDimensional ℝ V] in
theorem twice_mixed (A : End ℝ V) :
    LinearMap.trace ℝ (Twice V) (exchange V * twice A) = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (V × V)).symm
  let d := e.conj (LinearMap.prodMap (1 : End ℝ V) (-1 : End ℝ V))
  let a := exchange V * twice A
  have x : d * (d * a) = a := by
    apply LinearMap.ext
    intro v
    change WithLp.toLp 2 (- A v.snd, - - A v.fst) = _
    rw [neg_neg]
    rfl
  have y : d * a * d = -a := by
    apply LinearMap.ext
    intro v
    change WithLp.toLp 2 (- A (-v.snd), - A v.fst) = WithLp.toLp 2 (- - A v.snd, - A v.fst)
    rw [map_neg]
  have h := LinearMap.trace_mul_comm ℝ d (d*a)
  rw [x,y,map_neg] at h
  change LinearMap.trace ℝ (Twice V) a = 0
  linarith

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Norm estimates pass to both copies without loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem pair_norm {x y u v : V} {ε : ℝ} (e : 0 ≤ ε)
    (a : ‖x‖ ≤ ε*‖u‖) (b : ‖y‖ ≤ ε*‖v‖) :
    ‖WithLp.toLp 2 (x,y)‖ ≤ ε*‖WithLp.toLp 2 (u,v)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,mul_add]
  have ax := pow_le_pow_left₀ (norm_nonneg _) a 2
  have by' := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow] at ax by'
  exact add_le_add ax by'

theorem twice_contract {A : End ℝ V} (a : ∀ u, ‖A u‖ ≤ ‖u‖) (x : Twice V) :
    ‖twice A x‖ ≤ ‖x‖ := by
  have h u : ‖A u‖ ≤ 1*‖u‖ := by simpa using a u
  have r := pair_norm zero_le_one (h x.fst) (h x.snd)
  rw [one_mul] at r
  exact r

theorem twice_return {A : End ℝ V} {ε z : ℝ} (e : 0 ≤ ε)
    (a : ∀ u, ‖A u - z • u‖ ≤ ε * ‖u‖) (x : Twice V) :
    ‖twice A x - z • x‖ ≤ ε*‖x‖ :=
  pair_norm e (a x.fst) (a x.snd)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The same degree and power-length bound in all real, complex and quaternionic cases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {J : End ℝ V} {I : Type} {W : Submodule ℝ (I → ℝ)}
  {m L : ℕ}

theorem real_filter (hj : ComplexAxis J ∨ J = 0) (X : I → End ℝ V)
    (one : (1 : I → ℝ) ∈ W)
    (p : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (X i^j)) ∈ W^j)
    (q : ∀ j : ℕ, (fun i => LinearMap.trace ℝ V (J * X i^j)) ∈ W^j)
    (c : ∀ i x, X i (J x) = J (X i x)) (u : ∀ i x, ‖X i x‖ ≤ ‖x‖)
    (lp : 0 < L) (count : 4*m*L ≤ finrank ℝ V) :
    ∃ F : I → ℝ, F ∈ W^(8*L^2*m) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ Sums.size L ^ m) ∧
      (∀ i, ∀ r ∈ Finset.Icc 1 L, ∀ ξ : ℂ, ‖ξ‖ = 1 → (J = 0 → ξ.im = 0) →
        ∀ ε δ : ℝ, 0 ≤ ε → 2*ε ≤ 1 → 0 ≤ δ →
        (∀ x, ‖(X i^r) x - (ξ.re • x + ξ.im • J x)‖ ≤ ε * ‖x‖) →
        (∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
          |LinearMap.trace ℝ V (X i^j)| ≤ δ ∧ |LinearMap.trace ℝ V (J * X i^j)| ≤ δ) →
        2*(2*(finrank ℝ V:ℝ))+r*(2*δ+(2*finrank ℝ V)*(r*ε)) ≤ (m:ℝ)*L*r →
          |F i| ≤ (Sums.size L * (2*ε))^m) := by
  rcases hj with hj|hj
  · obtain ⟨F,w,a,b,k⟩ := axis_filter hj X one p q c u lp count
    refine ⟨F,w,a,b,?_⟩
    intro i r hr ξ d _ ε δ e t g close small budget
    apply k i r hr ξ d ε δ e t g close small
    have h : (finrank ℝ V:ℝ) ≤ 2*finrank ℝ V := by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ V)]
    have z : δ ≤ 2*δ := by linarith
    exact le_trans (by gcongr) budget
  subst J
  have pd (j : ℕ) : (fun i => LinearMap.trace ℝ (Twice V) ((twice (X i))^j)) ∈ W^j := by
    simp_rw [twice_pow,twice_trace]
    exact (W^j).smul_mem (2:ℝ) (p j)
  have qd (j : ℕ) : (fun i => LinearMap.trace ℝ (Twice V) (exchange V * (twice (X i))^j)) ∈ W^j := by
    simp_rw [twice_pow,twice_mixed]
    exact (W^j).zero_mem
  have co : 4*m*L ≤ finrank ℝ (Twice V) := by rw [twice_dim]; omega
  obtain ⟨F,w,a,b,k⟩ := axis_filter exchange_axis (fun i => twice (X i)) one pd qd
    (fun i => twice_swap (X i)) (fun i => twice_contract (u i)) lp co
  refine ⟨F,w,?_,b,?_⟩
  · intro i m
    apply a
    rw [m,twice_one]
  intro i r hr ξ d re ε δ e t g close small budget
  apply k i r hr ξ d ε (2*δ) e t (by positivity)
  · intro x
    rw [twice_pow,re rfl,zero_smul,add_zero]
    apply twice_return e _ x
    intro y
    simpa using close y
  · intro j jp jr ne
    rw [twice_pow,twice_trace,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),twice_mixed,abs_zero]
    exact ⟨mul_le_mul_of_nonneg_left (small j jp jr ne).1 (by norm_num),by positivity⟩
  rw [twice_dim,Nat.cast_mul,Nat.cast_ofNat]
  exact budget

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Degree of ordinary powers of contractions. Adapted from PowerGap.TraceRows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Type} {f : I → End ℝ E} {W : Submodule ℝ (I → ℝ)}
open Finset

theorem power_entry (rows : ∀ x y : E, (fun i => ⟪f i x,y⟫) ∈ W)
    (n : ℕ) (x y : E) : (fun i => ⟪((f i)^n) x,y⟫) ∈ W^n := by
  let d := stdOrthonormalBasis ℝ E
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero,one_apply_eq_self]
    simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using
      ((1 : Submodule ℝ (I → ℝ)).smul_mem ⟪x,y⟫
        (Submodule.one_le.mp (le_refl (1 : Submodule ℝ (I → ℝ)))))
  | succ n ih =>
    have eq : (fun i => ⟪((f i)^(n+1)) x,y⟫) =
        ∑ j, (fun i => ⟪f i x,d j⟫) * (fun i => ⟪((f i)^n) (d j),y⟫) := by
      ext i
      rw [Finset.sum_apply,pow_succ,mul_apply_eq_comp,← LinearMap.adjoint_inner_right,
        ← d.sum_inner_mul_inner]
      simp only [Pi.mul_apply,LinearMap.adjoint_inner_right]
    rw [eq,pow_succ']
    exact (W*W^n).sum_mem (fun j _ => Submodule.mul_mem_mul (rows x (d j)) (ih (d j) y))

theorem trace_entry (rows : ∀ x y : E, (fun i => ⟪f i x,y⟫) ∈ W) (n : ℕ) (X : End ℝ E) :
    (fun i => LinearMap.trace ℝ E (X * (f i)^n)) ∈ W^n := by
  let b := stdOrthonormalBasis ℝ E
  have eq : (fun i => LinearMap.trace ℝ E (X * (f i)^n)) =
      ∑ j, (fun i => ⟪((f i)^n) (b j),LinearMap.adjoint X (b j)⟫) := by
    ext i
    rw [LinearMap.trace_eq_sum_inner _ b,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_apply_eq_comp,LinearMap.adjoint_inner_right,real_inner_comm]
  rw [eq]
  exact (W^n).sum_mem fun _ _ => power_entry rows n _ _

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The orthogonal compression of a rotation on a real subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  {V : Rot E} {I : Type} {f : I → Rot E} {W : Submodule ℝ (I → ℝ)}

def pack (P : Submodule ℝ E) (A : E →L[ℝ] E) : End ℝ P :=
  P.orthogonalProjectionOnto.toLinearMap.comp (A.toLinearMap.comp P.subtype)

theorem pack_apply (x : P) : (pack P X x : E) = P.starProjection (X x) := rfl

theorem pack_one : pack P 1 = 1 := by
  ext x
  exact Submodule.starProjection_mem_subspace_eq_self x

theorem packed_rows (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (x y : P) : (fun i => ⟪pack P (op (f i)) x,y⟫) ∈ W := by
  have h (i : I) : ⟪pack P (op (f i)) x,y⟫ = ⟪op (f i) x,(y:E)⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  simp_rw [h]
  exact rows x y

theorem pack_contract (V : Rot E) (x : P) : ‖pack P (op V) x‖ ≤ ‖x‖ := by
  change ‖P.starProjection (op V x)‖ ≤ ‖(x:E)‖
  exact (P.norm_starProjection_apply_le _).trans_eq (V.norm_map _)

def Preserves (P : Submodule ℝ E) (J : E →L[ℝ] E) : Prop :=
  ∀ x, P.starProjection (J x) = J (P.starProjection x)

theorem pack_on (h : Preserves P J) (x : P) : (pack P J x : E) = J x := by
  rw [pack_apply,h,Submodule.starProjection_mem_subspace_eq_self]

theorem pack_commutes (h : Preserves P J) (g : ∀ x, X (J x) = J (X x)) (x : P) :
    pack P X (pack P J x) = pack P J (pack P X x) := by
  apply Subtype.ext
  rw [pack_on h,pack_apply,pack_on h,g,h,pack_apply]

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Compression respects each admissible field structure. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  {K : E →L[ℝ] E}

theorem imaginary_orthogonal (a : Imaginary J) (x : E) :
    ‖J x‖ = ‖x‖ ∧ ⟪x,J x⟫ = 0 := by
  have sq : J (J x) = -x := by
    rw [←mul_apply_eq_comp,a.square]
    rfl
  have t : ⟪J x,J x⟫ = ⟪x,x⟫ := by
    rw [←ContinuousLinearMap.adjoint_inner_right,a.skew,neg_apply,sq,neg_neg]
  have u := ContinuousLinearMap.adjoint_inner_right J x x
  rw [a.skew,neg_apply,inner_neg_right,real_inner_comm x] at u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at t
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp t,by linarith⟩

theorem pack_axis (h : Preserves P J) (a : Imaginary J) : ComplexAxis (pack P J) := by
  constructor
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (pack P J (pack P J x):E) = -(x:E)
    rw [pack_on h,pack_on h,←mul_apply_eq_comp,a.square]
    rfl
  · intro x
    change ‖(pack P J x:E)‖ = ‖(x:E)‖
    rw [pack_on h]
    exact (imaginary_orthogonal a x).1
  intro x
  change ⟪(x:E),(pack P J x:E)⟫ = 0
  rw [pack_on h]
  exact (imaginary_orthogonal a x).2

theorem pack_scalar (h : Preserves P J) (s : ScalarList J K) :
    ComplexAxis (pack P J) ∨ pack P J = 0 := by
  rcases s with ⟨e,_⟩ | ⟨a,_⟩ | ⟨a,_⟩
  · right
    subst J
    ext x
    rw [pack_on h]
    rfl
  · exact Or.inl (pack_axis h a)
  · exact Or.inl (pack_axis h a)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Powers of a compression near an invariant subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  {V : Rot E} {η ε : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem three (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

def Shift (P : Submodule ℝ E) (V : Rot E) (ε : ℝ) : Prop :=
  ‖P.starProjection * op V - op V * P.starProjection‖ ≤ ε

theorem shift_bound (h : Shift P V η) (x : P) :
    ‖(pack P (op V) x:E) - op V x‖ ≤ η * ‖x‖ := by
  have m := (P.starProjection * op V - op V * P.starProjection).le_of_opNorm_le h (x:E)
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,Submodule.starProjection_mem_subspace_eq_self] at m
  exact m

theorem pack_power_norm (n : ℕ) (V : Rot E) (x : P) :
    ‖(pack P (op V)^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (pack_contract V _).trans ih

theorem packed_power (h : Shift P V η) (j : ℕ) (x : P) :
    ‖((pack P (op V)^j) x:E) - op (V^j) x‖ ≤ j * η * ‖x‖ := by
  induction j with
  | zero => simp [pow_zero]
  | succ j ih =>
    let y := (pack P (op V)^j) x
    have e : 0 ≤ η := (norm_nonneg _).trans h
    have q := (shift_bound h y).trans (mul_le_mul_of_nonneg_left (pack_power_norm j V x) e)
    have f : ‖op V y - op V (op (V^j) x)‖ ≤ j * η * ‖x‖ := by
      rw [←map_sub]
      exact le_trans (V.norm_map _).le ih
    rw [pow_succ',pow_succ',map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    refine (three _ (op V y) _).trans ((add_le_add q f).trans_eq ?_)
    push_cast
    ring

theorem packed_return (h : Shift P V η) (s : Preserves P J) {r : ℕ} {ξ : ℂ}
    (close : ∀ x : P, ‖op (V^r) x - (ξ.re • (x:E) + ξ.im • J x)‖ ≤ ε * ‖x‖) (x : P) :
    ‖(pack P (op V)^r) x - (ξ.re • x + ξ.im • pack P J x)‖ ≤
      (r*η+ε)*‖x‖ := by
  change ‖((pack P (op V)^r) x:E) - (ξ.re • (x:E) + ξ.im • (pack P J x:E))‖ ≤ _
  rw [pack_on s,add_mul]
  exact (three _ (op (V^r) x) _).trans (add_le_add (packed_power h r x) (close x))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Recover the ambient projected trace and bound the error on the smaller space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  {V : Rot E} {η : ℝ}

theorem pack_trace (s : Preserves P J) (X : E →L[ℝ] E) :
    LinearMap.trace ℝ P (pack P J * pack P X) = realTr (J * P.starProjection * X) := by
  let a : P →ₗ[ℝ] E := J.toLinearMap.comp P.subtype
  let b : E →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp X.toLinearMap
  have q : pack P X * pack P J = b.comp a := by
    have e : a = P.subtype.comp (pack P J) := by
      apply LinearMap.ext
      intro x
      exact (pack_on s x).symm
    rw [e]
    rfl
  rw [LinearMap.trace_mul_comm ℝ,q,LinearMap.trace_comp_comm']
  rfl

theorem pack_trace_err {U T : End ℝ P}
    (b : ∀ x, ‖U x - T x‖ ≤ η * ‖x‖) :
    |LinearMap.trace ℝ P U - LinearMap.trace ℝ P T| ≤ (finrank ℝ P:ℝ)*η := by
  let d := stdOrthonormalBasis ℝ P
  rw [←map_sub,LinearMap.trace_eq_sum_inner _ d]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin (finrank ℝ P), η) ?_ (by simp)
  apply Finset.sum_le_sum
  intro j _
  have q := b (d j)
  rw [d.orthonormal.1 j,mul_one] at q
  rw [LinearMap.sub_apply]
  exact (abs_real_inner_le_norm _ _).trans (by rw [d.orthonormal.1 j,one_mul];exact q)

theorem pack_power_err (h : Shift P V η) (j : ℕ) (x : P) :
    ‖(pack P (op V)^j) x - pack P (op (V^j)) x‖ ≤ j*η*‖x‖ := by
  let y := (pack P (op V)^j) x
  have k := P.norm_starProjection_apply_le ((y:E) - op (V^j) x)
  rw [map_sub,Submodule.starProjection_mem_subspace_eq_self] at k
  exact k.trans (packed_power h j x)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A normalized ambient trace bound for either coordinate controls the compressed power sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  {V : Rot E} {η δ : ℝ} {j r : ℕ}

theorem pack_norm (g : ∀ x, ‖J x‖ ≤ ‖x‖) (x : P) : ‖pack P J x‖ ≤ ‖x‖ :=
  (P.norm_starProjection_apply_le (J (x:E))).trans (g x)

theorem raw_bound [Nontrivial E] (h : |tau X| ≤ δ) :
    |realTr X| ≤ (finrank ℝ E:ℝ)*δ := by
  have a : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℝ E)
  rw [tau_eq,abs_mul,abs_inv] at h
  change |(finrank ℝ E:ℝ)|⁻¹ * |realTr X| ≤ δ at h
  rw [abs_of_pos a] at h
  exact (inv_mul_le_iff₀ a).mp h

theorem compressed_trace [Nontrivial E] (h : Shift P V η)
    (s : Preserves P J) (g : ∀ x, ‖J x‖ ≤ ‖x‖) (le : j ≤ r)
    (small : |tau (J * P.starProjection * op (V^j))| ≤ δ) :
    |LinearMap.trace ℝ P (pack P J * pack P (op V)^j)| ≤
      (finrank ℝ E:ℝ)*(r*η+δ) := by
  have a (x : P) : ‖(pack P J * pack P (op V)^j) x - (pack P J * pack P (op (V^j))) x‖ ≤
      j*η*‖x‖ := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,←map_sub]
    exact (pack_norm g _).trans (pack_power_err h j x)
  have b := pack_trace_err a
  rw [pack_trace s] at b
  have w : 0 ≤ η := (norm_nonneg _).trans h
  have l : (finrank ℝ P:ℝ) * (j*η) ≤ (finrank ℝ E:ℝ) * (r*η) := by
    have := P.finrank_le
    gcongr
  rw [mul_add]
  have tri (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (tri _ _).trans (add_le_add (b.trans l) (raw_bound small))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The field projection gives both trace coordinates simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] {K : E →L[ℝ] E} {V : Rot E} {η δ : ℝ} {j r : ℕ}

def Tested (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < r → 2*j ≠ r →
    |tau (P.starProjection * op (V^j))| ≤ δ ∧
    |tau (J * P.starProjection * op (V^j))| ≤ δ

theorem both_traces (h : Shift P V η)
    (s : Preserves P J) (a : ScalarList J K) (b : Tested P J V r δ)
    (jp : 0 < j) (jr : j < r) (ne : 2*j ≠ r) :
    |LinearMap.trace ℝ P (pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ) ∧
    |LinearMap.trace ℝ P (pack P J * pack P (op V)^j)| ≤ (finrank ℝ E:ℝ)*(r*η+δ) := by
  rcases b j jp jr ne with ⟨p,q⟩
  constructor
  · have c : Preserves P 1 := fun _ => rfl
    have w := compressed_trace (δ := δ) h c (fun _ => le_rfl) jr.le (by rw [one_mul]; exact p)
    rwa [pack_one,one_mul] at w
  · have g (x : E) : ‖J x‖ ≤ ‖x‖ := by
      rcases a with ⟨k,_⟩ | ⟨i,_⟩ | ⟨i,_⟩
      · rw [k,zero_apply,norm_zero]
        exact norm_nonneg _
      · exact (imaginary_orthogonal i x).1.le
      · exact (imaginary_orthogonal i x).1.le
    exact compressed_trace h s g jr.le q

omit [Nontrivial E] in
theorem real_axis (s : Preserves P J) (a : ScalarList J K)
    [Nontrivial P] (h : pack P J = 0) : J = 0 := by
  rcases a with ⟨k,_⟩ | ⟨i,_⟩ | ⟨i,_⟩
  · exact k
  all_goals
    obtain ⟨x,hx⟩ := exists_ne (0:P)
    have u := (pack_axis s i).iso x
    rw [h,LinearMap.zero_apply,norm_zero] at u
    exact False.elim ((norm_pos_iff.mpr hx).ne u)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A low-degree order test using projected moments of the original powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L : ℕ}

def ScalarOn (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ (J = 0 → ξ.im = 0) ∧
    ∀ x : P, ‖op (V^r) x - (ξ.re • (x:E) + ξ.im • J x)‖ ≤ ε * ‖x‖

def fits (d m L r : ℕ) (η ε δ : ℝ) : Prop :=
  2*(2*(d:ℝ))+r*(2*(d*(r*η+δ))+(2*d)*(r*(r*η+ε))) ≤ (m:ℝ)*L*r

theorem compression_filter (s : ScalarList J K) (h : Preserves P J)
    (X : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (X i) x,y⟫) ∈ W)
    (c : ∀ i x, op (X i) (J x) = J (op (X i) x))
    (lp : 0 < L) (count : 4*m*L ≤ finrank ℝ P) :
    ∃ F : I → ℝ, F ∈ W^(8*L^2*m) ∧ (∀ i, X i = 1 → F i = 1) ∧
      (∀ i, |F i| ≤ Sums.size L ^ m) ∧
      (∀ i, ∀ r ∈ Finset.Icc 1 L, ∀ η ε δ : ℝ, 0 ≤ ε → 2*(r*η+ε) ≤ 1 → 0 ≤ δ →
        Shift P (X i) η → ScalarOn P J (X i) r ε → Tested P J (X i) r δ →
        fits (finrank ℝ E) m L r η ε δ →
        |F i| ≤ (Sums.size L * (2*(r*η+ε)))^m) := by
  let Y i := pack P (op (X i))
  have low (j : ℕ) : (fun i => LinearMap.trace ℝ P (Y i^j)) ∈ W^j := by
    simpa only [one_mul] using trace_entry (packed_rows (P := P) rows) j 1
  have high (j : ℕ) : (fun i => LinearMap.trace ℝ P (pack P J * (Y i^j))) ∈ W^j :=
    trace_entry (packed_rows rows) j (pack P J)
  obtain ⟨F,w,a,b,k⟩ := real_filter (pack_scalar h s) Y one low high
    (fun i => pack_commutes h (c i)) (fun i => pack_contract (X i)) lp count
  refine ⟨F,w,?_,b,?_⟩
  · intro i m
    apply a
    simp only [Y,m,map_one,pack_one]
  intro i r hr η ε δ e t g shift ret small budget
  obtain ⟨ξ,u,v,z⟩ := ret
  have w₀ : 0 ≤ η := (norm_nonneg _).trans shift
  apply k i r hr ξ u (fun eq => v (real_axis h s eq)) (r*η+ε) (finrank ℝ E*(r*η+δ))
    (by positivity) t (by positivity) (packed_return shift h z)
    (fun _ jp jr ne => both_traces shift h s small jp jr ne)
  have := P.finrank_le
  unfold fits at budget
  exact le_trans (by gcongr) budget

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A polynomial test on every relative product with the same projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}

def Near (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) (Q L : ℕ) (η ε δ : ℝ) : Prop :=
  ∃ r ∈ Finset.Icc 1 L, Q < r ∧ Shift P V η ∧ ScalarOn P J V r ε ∧ Tested P J V r δ

structure Cost (d m Q L : ℕ) (η ε δ : ℝ) : Prop where
  lp : 0 < L
  shift : 0 ≤ η
  scalar : 0 ≤ ε
  quiet : 0 ≤ δ
  small : 2*(L*η+ε) ≤ 1
  room : ∀ r : ℕ, Q < r → r ≤ L → fits d m L r η ε δ

def suppression (m L : ℕ) (η ε : ℝ) :=
  (Sums.size L * (2*(L*η+ε)))^m

theorem compressed_matrix (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (c : ∀ i j, Commute J (op ((f i)⁻¹ * f j)))
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : 4*m*L ≤ finrank ℝ P) (budget : Cost (finrank ℝ E) m Q L η ε δ) :
    ∃ T : I → I → ℝ, (∀ i, T i ∈ W^(8*L^2*m)) ∧
      (∀ i, T i i = 1) ∧ (∀ i j, |T i j| ≤ Sums.size L ^ m) ∧
      (∀ i j, Near P J ((f i)⁻¹*f j) Q L η ε δ → |T i j| ≤ suppression m L η ε) := by
  have coord (i : I) (x y : E) : (fun j => ⟪op ((f i)⁻¹*f j) x,y⟫) ∈ W := by
    have e (j : I) : ⟪op ((f i)⁻¹*f j) x,y⟫ = ⟪op (f j) x,op (f i) y⟫ := by
      rw [map_mul,←ContinuousLinearMap.adjoint_inner_left,counit]
      rfl
    simp_rw [e]
    exact rows x (op (f i) y)
  have center (i j : I) (x : E) : op ((f i)⁻¹*f j) (J x) = J (op ((f i)⁻¹*f j) x) :=
    DFunLike.congr_fun (c i j).eq.symm x
  choose T mem diag bound hit using fun i => compression_filter s h (fun j => (f i)⁻¹*f j)
    one (coord i) (center i) budget.lp count
  refine ⟨T,mem,fun i => diag i i (inv_mul_cancel _),bound,?_⟩
  intro i j near
  obtain ⟨r,hr,lo,p,q,t⟩ := near
  have lr := (Finset.mem_Icc.mp hr).2
  have hy := budget.shift
  have he := budget.scalar
  have ld : 2*(r*η+ε) ≤ 2*(L*η+ε) := by gcongr
  have sm : 0 ≤ Sums.size L := by unfold Sums.size; positivity
  refine (hit i j r hr η ε δ he (ld.trans budget.small) budget.quiet p q t (budget.room r lo lr)).trans ?_
  unfold suppression
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ld sm) _

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Use the ordinary test on small orders and the compressed test at larger orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front

theorem two_tests (w : Spectrum.Screen (Labels E) Q H N o t z a)
    (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q z ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (count : 4*m*L ≤ finrank ℝ P) (budget : Cost (finrank ℝ E) m Q L η ε δ)
    (first : a^N * Sums.size L ^ m ≤ u)
    (second : 2*suppression m L η ε ≤ u)
    (all : ∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) ∨ Near P J ((f i)⁻¹*f j) Q L η ε δ) :
    ∃ R : I → I → ℝ, (∀ i, R i ∈ W^(orderDegree N t Q o+8*L^2*m)) ∧
      (∀ i, R i i = 1) ∧ (∀ i j, i ≠ j → |R i j| ≤ u) := by
  obtain ⟨A,aw,ad,ab,ak⟩ := detect_matrix w s f safe thin one rows
  obtain ⟨B,bw,bd,bb,bk⟩ := compressed_matrix s h f (fun i j => (safe i j).central) one rows count budget
  refine ⟨fun i j => A i j * B i j,?_,?_,?_⟩
  · intro i
    rw [pow_add]
    exact Submodule.mul_mem_mul (aw i) (bw i)
  · intro i
    change A i i * B i i = 1
    rw [ad,bd,one_mul]
  intro i j ne
  rw [abs_mul]
  rcases all i j ne with l|r
  · exact (mul_le_mul (ak i j ne l) (bb i j) (abs_nonneg _) (pow_nonneg w.pos _)).trans first
  exact (mul_le_mul (ab i j) (bk i j r) (abs_nonneg _) (by norm_num)).trans second

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Cardinality from the combined row rank. Adapted from PowerGap.FrontDetectRank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
   {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front

theorem row_rank [Fintype I] (f : I → Rot E) {M k : ℕ}
    (make : ∀ W : Submodule ℝ (I → ℝ), (1 : I → ℝ) ∈ W →
      (∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W) →
      ∃ R : I → I → ℝ, (∀ i, R i ∈ W^M) ∧
        (∀ i, R i i = 1) ∧ (∀ i j, i ≠ j → |R i j| ≤ u^k))
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ ℝ) k M:ℝ)*(u^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ ℝ) k M := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  obtain ⟨T,mem,diag,hit⟩ := make W one rows
  let v : I → ℝ := fun _ => 1
  have corr (i j : I) (ne : i ≠ j) : |⟪v i,v j⟫^k*T i j| ≤ u^k := by
    simpa only [v,real_inner_self_eq_norm_sq,norm_one,one_pow,one_mul] using hit i j ne
  have g := polynomial_code (a := u) (stdOrthonormalBasis ℝ ℝ) v (fun _ => norm_one) p M k T
    mem diag corr
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at g
  exact g (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Size of a finite family with a scalar return on every relative product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front

theorem combined_card [Fintype I]
    (big : 6000001 ≤ t)
    (w : Spectrum.Screen (Labels E) Q H N o t z a)
    (s : ScalarList J K) (h : Preserves P J)
    (f : I → Rot E) (safe : ∀ i j, ReturnRule J H Q z ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (count : 4*m*L ≤ finrank ℝ P) (budget : Cost (finrank ℝ E) m Q L η ε δ)
    (dim : finrank ℝ E ≤ t^3000001)
    (deg : orderDegree N t Q o + 8*L^2*m ≤ finrank ℝ E*t^r)
    (room : 2+r ≤ j) (hi : j ≤ 3000001)
    (first : a^N * Sums.size L ^ m ≤ invPower t 11^(finrank ℝ E*t^j))
    (second : 2*suppression m L η ε ≤ invPower t 11^(finrank ℝ E*t^j))
    (all : ∀ i j, i ≠ j → Resonance J Q ((f i)⁻¹*f j) ∨ Near P J ((f i)⁻¹*f j) Q L η ε δ) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have sz : finrank ℝ ℝ ≤ finrank ℝ E*t^j := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  have sm := filter_small (i:=10) big dp dim sz deg room le_rfl (by omega)
  apply le_trans _ (filter_price big dp dim sz deg room le_rfl hi)
  exact row_rank f
    (fun _ one rows => two_tests w s h f safe thin one rows count budget first second all) sm

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The number of disjoint blocks of slots and the room for integer rounding. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

structure Blocks (d t m : ℕ) : Prop where
  small : m*t^600000 ≤ d
  large : d ≤ m*t^600001
  pos : 0 < m

theorem blocks (big : 6000001 ≤ t) (low : t^600000 ≤ d) :
    Blocks d t (d/t^600000) := by
  have tp : 0 < t := by omega
  have a := pow_pos tp 600000
  have s : 1 ≤ d/t^600000 := (Nat.le_div_iff_mul_le a).mpr (by rwa [one_mul])
  refine ⟨Nat.div_mul_le_self _ _,?_,s⟩
  have p : d/t^600000+1 ≤ (d/t^600000)*t :=
    le_trans (by omega : d/t^600000+1 ≤ d/t^600000*2) (Nat.mul_le_mul_left _ (by omega))
  have h := (Nat.lt_mul_div_succ d a).le.trans (Nat.mul_le_mul_left _ p)
  rw [mul_left_comm,←pow_succ] at h
  exact h

theorem block_count (big : 6000001 ≤ t) (b : Blocks d t m) (h : d ≤ 2*n) :
    4*m*t^490000 ≤ n := by
  have tp : 0 < t := by omega
  have a : 8*t^490000 ≤ t^600000 := by
    calc
      _ ≤ t*t^490000 := Nat.mul_le_mul_right _ (by omega)
      _ = t^490001 := (pow_succ' t 490000).symm
      _ ≤ _ := Nat.pow_le_pow_right tp (by decide)
  have w := (Nat.mul_le_mul_left m a).trans (b.small.trans h)
  rw [←mul_assoc,mul_comm m 8, mul_assoc] at w
  rw [mul_assoc]
  omega

theorem small_exponent (b : Blocks d t m) :
    m*t^980000 ≤ d*t^380000 := by
  have q := Nat.mul_le_mul_right (t^380000) b.small
  rw [mul_assoc,← pow_add] at q
  exact q

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Room for both polynomial degrees on the same relative products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem block_degree (big : 6000001 ≤ t) (b : Blocks d t m) :
    8*(t^490000)^2*m ≤ d*t^380001 := by
  rw [← pow_mul,show 490000*2 = 980000 by decide, mul_comm _ m, mul_left_comm]
  refine (Nat.mul_le_mul_left 8 (small_exponent b)).trans ?_
  rw [mul_left_comm, pow_succ' t 380000]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (by omega))

theorem combined_degree (big : 6000001 ≤ t) (b : Blocks d t m) :
    orderDegree (d*t^100) t (t^125000) (t^12) + 8*(t^490000)^2*m ≤ d*t^380002 := by
  have q := degree_price big (le_refl (t^125000)) d 100
  have a := q.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0<t)
    (by decide : 100+125000+19 ≤ 380001)))
  refine (add_le_add a (block_degree big b)).trans ?_
  rw [←two_mul,mul_left_comm,pow_succ' t 380001]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (by omega))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Basic bounds for the sup norm and suppression of the polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem tower_join (big : 6000001 ≤ t) (i : ℕ) :
    tower t i * tower t i ≤ tower t (i+1) := by
  rw [tower,tower,←pow_add,pow_succ' t i,←two_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))

theorem tower_raise (t i j : ℕ) : tower t i ^ (t^j) = tower t (i+j) := by
  rw [tower,tower,←pow_mul,pow_add]

theorem tower_ge_one (t i : ℕ) : 1 ≤ tower t i :=
  one_le_pow₀ (by norm_num)

theorem natural_bound (big : 6000001 ≤ t) (i : ℕ) (h : i ≤ 10000000) :
    ((t:ℝ)^i) ≤ tower t 3 := by
  simpa only [Nat.cast_pow] using polynomial_le_tower big h 3 le_rfl

theorem base_size (big : 6000001 ≤ t) :
    48*((t^490000:ℕ):ℝ)^4 ≤ tower t 3 := by
  have h : 48 ≤ (t:ℝ) := by exact_mod_cast (by omega : 48 ≤ t)
  rw [Nat.cast_pow,←pow_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^(490000*4))).trans ?_
  rw [←pow_succ']
  exact natural_bound big _ (by decide)

theorem size_small (big : 6000001 ≤ t) : Sums.size (t^490000) ≤ tower t 980004 := by
  unfold Sums.size
  refine (pow_le_pow_left₀ (by positivity) (base_size big) _).trans ?_
  rw [←pow_mul t,show 490000*2 = 980000 by decide,pow_mul _ 2, sq]
  exact (pow_le_pow_left₀ (mul_nonneg (tower_pos t 3).le (tower_pos t 3).le) (tower_join big 3) _).trans_eq (tower_raise t 4 980000)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The short-order suppression pays for the sup norm of the other polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem radius_base (big : 6000001 ≤ t) :
    (invPower t 11)⁻¹ ≤ tower t 3 := by
  rw [invPower,inv_inv]
  exact polynomial_le_tower big (by decide : 11 ≤ 10000000) 3 le_rfl

theorem weak_price (big : 6000001 ≤ t) (b : Blocks d t m) :
    Sums.size (t^490000) ^ m ≤ tower t 380005 ^ d := by
  have h : 0 ≤ Sums.size (t^490000) := by unfold Sums.size; positivity
  refine (pow_le_pow_left₀ h (size_small big) m).trans ?_
  have c : m*t^980004 ≤ d*t^380005 := by
    have h := Nat.mul_le_mul_right (t^4) (small_exponent b)
    rw [mul_assoc,mul_assoc,←pow_add,←pow_add] at h
    exact h.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [tower,tower,←pow_mul,←pow_mul,mul_comm _ m,mul_comm _ d]
  exact pow_le_pow_right₀ (by norm_num) c

theorem weak_suppression (big : 6000001 ≤ t) (b : Blocks d t m) :
    (tower t 900000)⁻¹^(d*t^100) * Sums.size (t^490000)^m ≤ invPower t 11^(d*t^385000) := by
  have v : 0 < invPower t 11 := inv_pos.mpr (power_pos big _)
  have q := tower_pos t 900000
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm _ (invPower t 11 ^ _),
      ← inv_mul_le_iff₀ (by positivity),←inv_pow]
  have h : (invPower t 11)⁻¹ ^ (d*t^385000) ≤ tower t 385003 ^ d := by
    rw [mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
      (radius_base big) _).trans_eq (tower_raise t 3 385000)) _
  have z := (weak_price big b).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 380005 ≤ 385003)) d)
  refine (mul_le_mul h z (by unfold Sums.size; positivity) (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow,mul_comm d,pow_mul,tower_raise]
  exact pow_le_pow_left₀ (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)
    ((tower_join big 385003).trans (tower_mono big (by decide))) _

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The return error dominates the coefficient bound and the cost of the rank argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

def precision (t : ℕ) := (tower t 1000000)⁻¹

theorem precision_pos (t : ℕ) : 0 < precision t := inv_pos.mpr (tower_pos _ _)

theorem charge_step (big : 6000001 ≤ t) {x : ℝ} (a : x ≤ tower t i) :
    x * (tower t (i+1))⁻¹ ≤ (tower t i)⁻¹ := by
  rw [mul_inv_le_iff₀ (tower_pos _ _),←mul_le_mul_iff_right₀ (tower_pos t i),
    ←mul_assoc,mul_inv_cancel₀ (tower_pos _ _).ne',one_mul]
  exact (mul_le_mul_of_nonneg_left a (tower_pos _ _).le).trans (tower_join big i)

theorem initial_error (big : 6000001 ≤ t) :
    2*(((t^490000:ℕ):ℝ)*precision t+precision t) ≤ (tower t 999999)⁻¹ := by
  have tp : (4:ℝ) ≤ t := by exact_mod_cast (by omega : 4 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^490000 := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc]
  apply charge_step big
  refine le_trans (b := (t:ℝ)^(490000+1)) ?_
    ((natural_bound big _ (by decide)).trans (tower_mono big (by decide)))
  rw [pow_succ' (t:ℝ) 490000]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^490000)
  linarith

theorem small_error (big : 6000001 ≤ t) :
    2*(((t^490000:ℕ):ℝ)*precision t+precision t) ≤ 1 :=
  (initial_error big).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))

theorem base_decay (big : 6000001 ≤ t) (m : ℕ) :
    suppression m (t^490000) (precision t) (precision t) ≤ (tower t 999998)⁻¹^m := by
  have s : 0 ≤ Sums.size (t^490000) := by unfold Sums.size; positivity
  have v := precision_pos t
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_left (initial_error big) s).trans ?_
  exact charge_step big ((size_small big).trans (tower_mono big (by decide)))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! A uniform rank bound for the second test including the cost of the first. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem block_growth (big : 6000001 ≤ t) (b : Blocks d t m) :
    tower t 385004 ^ d ≤ tower t 999998 ^ m := by
  have tp : 0 < t := by omega
  have h : t^385004*d ≤ t^999998*m := by
    have a := Nat.mul_le_mul_left (t^385004) b.large
    rw [mul_left_comm _ m,←pow_add,mul_comm m] at a
    exact a.trans (Nat.mul_le_mul_right m (Nat.pow_le_pow_right tp (by decide)))
  rw [tower,tower,←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem strong_suppression (big : 6000001 ≤ t) (b : Blocks d t m) (dp : 0 < d) :
    2*suppression m (t^490000) (precision t) (precision t) ≤ invPower t 11^(d*t^385000) := by
  refine (mul_le_mul_of_nonneg_left (base_decay big m) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have v : 0 < invPower t 11 := inv_pos.mpr (power_pos big _)
  have u := tower_pos t 999998
  rw [inv_pow,mul_inv_le_iff₀ (by positivity),←inv_mul_le_iff₀ (by positivity),←inv_pow]
  have h : (invPower t 11)⁻¹ ^ (d*t^385000) ≤ tower t 385003 ^ d := by
    rw [mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
      (radius_base big) _).trans_eq (tower_raise t 3 385000)) _
  have c : 2 ≤ tower t 385003 := le_trans (by norm_num : (2:ℝ) ≤ 128) (large_tower big (by decide))
  have a := c.trans (le_self_pow₀ (tower_ge_one _ _) dp.ne')
  refine (mul_le_mul h a (by norm_num) (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)
    (tower_join big 385003) d).trans (block_growth big b)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The power sums leave enough slots for every order above the first cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem count_power (big : 6000001 ≤ t) (b : Blocks d t m) :
    10*(d:ℝ)*invPower t 115000 ≤ (m:ℝ)*((t^490000:ℕ):ℝ) := by
  have h : 10*d ≤ m*t^490000*t^115000 := by
    have v := Nat.mul_le_mul_left 10 b.large
    rw [mul_left_comm] at v
    refine v.trans ?_
    rw [mul_assoc,←pow_add]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_right _ (by omega : 10 ≤ t)).trans
      (le_trans (pow_succ' t 600001).symm.le (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [invPower,mul_inv_le_iff₀ (power_pos big _)]
  change 10*(d:ℝ) ≤ m*((t^490000:ℕ):ℝ)*((t^115000:ℕ):ℝ)
  exact_mod_cast h

theorem low_power (big : 6000001 ≤ t) (low : t^125000 < r) :
    1 ≤ (r:ℝ)*invPower t 115000 := by
  rw [invPower,le_mul_inv_iff₀ (power_pos big _),one_mul]
  change ((t^115000:ℕ):ℝ) ≤ r
  exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 115000 ≤ 125000)).trans low.le

theorem high_power (big : 6000001 ≤ t) (high : r ≤ t^490000) :
    (r:ℝ)*precision t ≤ invPower t 115000 ∧
    (r:ℝ)*(r*precision t+precision t) ≤ invPower t 115000 := by
  have tp : 0 < t := by omega
  have a : r*(r+1)*t^115000 ≤ t^1095001 := by
    have w : r+1 ≤ t^490001 := by
      have h := Nat.mul_le_mul_right (t^490000) (by omega : 2 ≤ t)
      rw [pow_succ']
      have := pow_pos tp 490000
      omega
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul high w)).trans_eq ?_
    rw [←pow_add,←pow_add]
  have h : (r:ℝ)*(r*precision t+precision t) ≤ invPower t 115000 := by
    rw [←add_one_mul,←mul_assoc,precision,invPower,mul_inv_le_iff₀ (tower_pos _ _),
      ←mul_le_mul_iff_right₀ (power_pos big 115000),←mul_assoc _ (power t 115000)⁻¹,mul_inv_cancel₀ (power_pos big _).ne',one_mul,
      mul_comm (power t 115000)]
    refine le_trans ?_ ((polynomial_le_tower big (by decide : 1095001 ≤ 10000000) 3 le_rfl).trans
      (tower_mono big (by decide)))
    change (r:ℝ)*(r+1)*((t^115000:ℕ):ℝ) ≤ ((t^1095001:ℕ):ℝ)
    exact_mod_cast a
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (precision_pos t).le)) (Nat.cast_nonneg _)).trans h,h⟩

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Explicit limits for the projected test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

set_option exponentiation.threshold 25000000
variable {t d m n i j k l r : ℕ}

theorem fits_of_room {p δ : ℝ} (a : 1 ≤ (r:ℝ)*δ)
    (b : (r:ℝ)*p ≤ δ) (c : (r:ℝ)*(r*p+p) ≤ δ)
    (e : 10*(d:ℝ)*δ ≤ (m:ℝ)*n) : fits d m n r p p δ := by
  unfold fits
  have a₁ := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg d)
  have b₁ := mul_le_mul_of_nonneg_left b (show 0 ≤ (d:ℝ)*r by positivity)
  have c₁ := mul_le_mul_of_nonneg_left c (show 0 ≤ (d:ℝ)*r by positivity)
  have e₁ := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg r)
  linarith only [a₁,b₁,c₁,e₁]

theorem cost (big : 6000001 ≤ t) (b : Blocks d t m) :
    Cost d m (t^125000) (t^490000) (precision t) (precision t) (invPower t 115000) := by
  have tp : 0 < t := by omega
  refine ⟨by positivity,(precision_pos t).le,(precision_pos t).le,
    (inv_pos.mpr (power_pos big _)).le,small_error big,?_⟩
  intro r hr high
  obtain ⟨v,w⟩ := high_power big high
  exact fits_of_room (low_power big hr) v w (count_power big b)

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! At a first return only the half-order can cause an exceptional trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {V : Rot E} {r : ℕ}
open Finset

structure Coherent (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E)
    (L : ℕ) (η ε δ : ℝ) : Prop where
  moves : Shift P V η
  sharp : ∀ i ≤ 2*L, 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2
  scalar : ∀ i ≤ L, 1/100 < bias J (V^i) → ScalarOn P J V i ε
  quiet : ∀ j ≤ L, bias J (V^j) ≤ 1/100 → bias J ((V^j)^2) ≤ 1/100 →
    |tau (P.starProjection * op (V^j))| ≤ δ ∧
    |tau (J * P.starProjection * op (V^j))| ≤ δ

omit [Nontrivial P] in
theorem half_order (s : ScalarList J K) (u : Coherent P J V L η ε δ)
    (le : r ≤ L) (hi : 1/100 < bias J (V^r))
    (early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100) :
    Tested P J V r δ := by
  intro j jp jr ne
  apply u.quiet j (jr.le.trans le) (early j jp jr)
  rw [←pow_mul,mul_comm j]
  by_cases sm : 2*j < r
  · exact early _ (by omega) sm
  apply le_of_not_gt
  intro b
  have v : 1-bias J ((V^r)⁻¹) ≤ (1/100)^2 := by
    rw [bias_reverse s]
    exact u.sharp r (by omega) hi
  have g := bias_step s (by norm_num) le_rfl (u.sharp (2*j) (by omega) b) v
  rw [show V^(2*j)*(V^r)⁻¹ = V^(2*j-r) by
    rw [mul_inv_eq_iff_eq_mul,←pow_add,Nat.sub_add_cancel (by omega)]] at g
  exact g.not_ge (early (2*j-r) (by omega) (by omega))

omit [Nontrivial P] in
theorem first_return (s : ScalarList J K) (u : Coherent P J V L η ε δ)
    (hit : Resonance J L V) :
    Resonance J Q V ∨ Near P J V Q L η ε δ := by
  let ix := (Icc 1 L).filter (fun i => 1/100 < bias J (V^i))
  have ne : ix.Nonempty := by
    obtain ⟨j,hj,g⟩ := hit
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := ix.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ ix from min'_mem ix ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  by_cases low : r ≤ Q
  · exact Or.inl ⟨r,mem_Icc.mpr ⟨rp,low⟩,h⟩
  right
  refine ⟨r,hr,lt_of_not_ge low,u.moves,u.scalar r rq h,half_order s u rq h ?_⟩
  intro j jp jr
  exact le_of_not_gt fun g => jr.not_ge (min'_le ix j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! Price of avoiding all the returns when testing relative products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 25000000

theorem resonant_bound [Fintype I] (big : 6000001 ≤ t)
    (s : ScalarList J K) (h : Preserves P J) (f : I → Rot E)
    (safe : ∀ i j, ReturnRule J (2^(t^944000)) (t^125000) (invPower t 1200) ((f i)⁻¹ * f j))
    (thin : ∀ i j, i ≠ j → bias J ((f i)⁻¹ * f j) ≤ 1/100)
    (control : ∀ i j, i ≠ j → Coherent P J ((f i)⁻¹ * f j) (t^490000)
      (precision t) (precision t) (invPower t 115000))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^600000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^3000001)
    (hit : ∀ i j, i ≠ j → Resonance J (t^490000) ((f i)⁻¹*f j)) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^385004) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have b := blocks big low
  have q : t^125000 ≤ t^757761 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨w⟩ := build_screen (labels_card E) big dp dim (pow_pos (by omega) _) q
    (by decide : 3 ≤ 100) (by decide) (by decide : 4 ≤ 1200) (by decide : 3 < 900000)
    (by decide : 900000 < 944000)
  exact combined_card (j := 385000) big w s h f safe thin (block_count big b half)
    (cost big b) dim (combined_degree big b) (by decide) (by decide)
    (weak_suppression big b) (strong_suppression big b dp)
    (fun i j ne => first_return s (control i j ne) (hit i j ne))

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end

/-! The relative-product theorem on the scales used for the trace argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum
open Module
open scoped ComplexConjugate Classical RealInnerProductSpace
namespace Plane
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] {K : E →L[ℝ] E} {I : Type} {t : ℕ}
set_option exponentiation.threshold 4000000000

open Front
def Secondary (P : Submodule ℝ E) (J : E →L[ℝ] E) (t : ℕ) (V : Rot E) :=
  Coherent P J V (t^12740000) (tower t 26000000)⁻¹ (tower t 26000000)⁻¹ (invPower t 2990000)

theorem avoids_returns (big : 120000000 ≤ t)
    (s : ScalarList J K) (h : Preserves P J) (S : Finset I) (f : I → Rot E)
    (safe : ∀ x ∈ S, ∀ y ∈ S, ReturnRule J (heightN t 24544000) (t^3250000) (invPower t 31200)
      ((f x)⁻¹ * f y))
    (thin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → bias J ((f x)⁻¹ * f y) ≤ 1/100)
    (control : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Secondary P J t ((f x)⁻¹ * f y))
    (half : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^15600000 ≤ finrank ℝ E) (dim : finrank ℝ E ≤ t^78000026)
    (large : 2^(finrank ℝ E*t^10010104) < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ Resonance J (t^12740000) ((f x)⁻¹*f y) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  have d : 6000001 ≤ t^26 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  by_contra! hit
  have rise (i : ℕ) : invPower (t^26) i = invPower t (26*i) := by
    rw [invPower,invPower,power,power,←pow_mul]
  have gap : precision (t^26) = (tower t 26000000)⁻¹ := by
    rw [precision,tower,tower,←pow_mul]
  have card := resonant_bound d s h (fun x : S => f x)
    (fun x y => by
      rw [←pow_mul,←pow_mul,rise]
      exact safe x x.property y y.property)
    (fun x y ne => thin x x.property y y.property (fun e => ne (Subtype.ext e)))
    (fun x y ne => by
      rw [←pow_mul,rise,gap]
      exact control x x.property y y.property (fun e => ne (Subtype.ext e)))
    half (by rw [←pow_mul];exact low) (by rw [←pow_mul];exact dim)
    (fun x y ne => by rw [←pow_mul];exact hit x x.property y y.property (fun e => ne (Subtype.ext e)))
  rw [←pow_mul,Fintype.card_coe] at card
  exact large.not_ge card

end Plane
end BGT.Gap.Power.Rotations.Sketch.Spectrum
end
