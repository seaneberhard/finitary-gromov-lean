/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopRound

/-! Direct and inverse powers in a product, and the cost of merging two slots. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

abbrev Slot := ℕ × ℕ
def charge (a : Slot) := a.1 + a.2
def term (a : Slot) (z : ℂ) := z^a.1 * (z⁻¹)^a.2
def powerSum {N : ℕ} (a : Slot) (z : Fin N → ℂ) := ∑ i, term a (z i)

theorem charge_add (a b : Slot) : charge (a+b) = charge a + charge b := by
  simp only [charge,Prod.fst_add,Prod.snd_add]
  omega

theorem term_add (a b : Slot) (z : ℂ) : term (a+b) z = term a z * term b z := by
  simp only [term,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem term_zero (z : ℂ) : term 0 z = 1 := by simp [term]
theorem charge_zero : charge 0 = 0 := rfl

variable {ι : Type} [DecidableEq ι] {N : ℕ} {s : Finset ι} {i : ι}

def size (s : Finset ι) (d : ι → Slot) := ∑ j ∈ s, charge (d j)
def mon (s : Finset ι) (d : ι → Slot) (x : ι → Fin N) (z : Fin N → ℂ) :=
  ∏ j ∈ s, term (d j) (z (x j))

def merge (d : ι → Slot) (i : ι) (a : Slot) := fun j => d j + if i = j then a else 0

theorem size_merge (d : ι → Slot) (hi : i ∈ s) (a : Slot) :
    size s (merge d i a) = size s d + charge a := by
  simp only [size,merge,charge_add,sum_add_distrib,apply_ite charge,charge_zero]
  rw [sum_ite_eq_of_mem _ _ (fun _ => charge a) hi]

theorem mon_merge (d : ι → Slot) (hi : i ∈ s) (a : Slot) (x : ι → Fin N) (z : Fin N → ℂ) :
    mon s (merge d i a) x z = mon s d x z * term a (z (x i)) := by
  simp only [mon,merge,term_add,prod_mul_distrib]
  simp only [apply_ite term,ite_apply,term_zero]
  rw [prod_ite_eq,ite_eq_left hi]

end Growth.ScalarGrid.Traces

end

/-! Summing over one free coordinate by swapping its value with an extra variable. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {ι : Type} [DecidableEq ι] {N : ℕ} {s : Finset ι} {i : ι}

open Function (update)

def exchange (a : ι) : ((ι → Fin N) × Fin N) ≃ ((ι → Fin N) × Fin N) where
  toFun p := (update p.1 a p.2,p.1 a)
  invFun p := (update p.1 a p.2,p.1 a)
  left_inv p := by simp
  right_inv p := by simp

theorem sum_update [Fintype ι] (a : ι) (f : (ι → Fin N) → ℂ) :
    ∑ x, ∑ y, f (update x a y) = (N:ℂ) * ∑ x, f x := by
  have e := Fintype.sum_equiv (exchange (N := N) a)
    (fun p => f (update p.1 a p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] using e

theorem update_inj (hi : i ∉ s) (x : ι → Fin N) (y : Fin N) :
    Set.InjOn (update x i y) (↑(insert i s) : Set ι) ↔ Set.InjOn x (s : Set ι) ∧
      y ∉ s.image x := by
  have e : Set.EqOn (update x i y) x (s : Set ι) :=
    fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ (show j ∈ s from hj))) y x
  have h : Set.InjOn (update x i y) (s : Set ι) ↔ Set.InjOn x (s : Set ι) :=
    ⟨fun t => t.congr e,fun t => t.congr e.symm⟩
  rw [coe_insert,Set.injOn_insert hi,h,Function.update_self,e.image_eq]
  simp only [Set.mem_image,mem_coe,mem_image]

theorem mon_update (hi : i ∉ s) (d : ι → Slot) (x : ι → Fin N) (y : Fin N)
    (z : Fin N → ℂ) :
    mon (insert i s) d (update x i y) z = mon s d x z * term (d i) (z y) := by
  rw [mon,prod_insert hi,Function.update_self,mul_comm]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

end Growth.ScalarGrid.Traces

end

/-! Insert one label, subtracting one term for each possible collision. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {ι : Type} [DecidableEq ι] {N : ℕ} {s : Finset ι} {i : ι}

def inc (s : Finset ι) (d : ι → Slot) (x : ι → Fin N) (z : Fin N → ℂ) :=
  open Classical in if Set.InjOn x (s : Set ι) then mon s d x z else 0

omit [DecidableEq ι] in
theorem remaining (x : ι → Fin N) (h : Set.InjOn x (s : Set ι)) (f : Fin N → ℂ) :
    (∑ y, if y ∉ s.image x then f y else 0) = (∑ y, f y) - ∑ j ∈ s, f (x j) := by
  rw [← sum_filter,← sum_image h,eq_sub_iff_add_eq]
  have e : univ.filter (fun y => y ∉ s.image x) = univ \ s.image x := by
    ext
    simp
  rw [e,sum_sdiff (subset_univ _)]

theorem insert_one (hi : i ∉ s) (d : ι → Slot) (x : ι → Fin N) (z : Fin N → ℂ) :
    (∑ y, inc (insert i s) d (Function.update x i y) z) =
      inc s d x z * powerSum (d i) z - ∑ j ∈ s, inc s (merge d j (d i)) x z := by
  classical
  by_cases h : Set.InjOn x (s : Set ι)
  · have e := remaining x h (fun y => mon s d x z * term (d i) (z y))
    simp only [inc,update_inj hi,mon_update hi,h,ite_true,true_and]
    rw [e,← mul_sum,powerSum]
    exact congrArg (_ - ·) (sum_congr rfl fun j hj => (mon_merge d hj _ x z).symm)
  · simp only [inc,update_inj hi,h,false_and,ite_false,sum_const_zero,zero_mul,sub_zero]

variable [Fintype ι]

def injectiveSum (s : Finset ι) (d : ι → Slot) (z : Fin N → ℂ) :=
  ∑ x, inc s d x z

theorem insert_sum (hi : i ∉ s) (d : ι → Slot) (z : Fin N → ℂ) :
    (N:ℂ) * injectiveSum (insert i s) d z =
      injectiveSum s d z * powerSum (d i) z - ∑ j ∈ s, injectiveSum s (merge d j (d i)) z := by
  have u := sum_update i (fun x => inc (insert i s) d x z)
  rw [injectiveSum,← u]
  simp_rw [insert_one hi]
  rw [sum_sub_distrib,← sum_mul,sum_comm (s := univ) (t := s)]
  rfl

end Growth.ScalarGrid.Traces

end

/-! Finite linear combinations of products of power sums, with degree and coefficient bookkeeping. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

inductive Expression where
  | one
  | add (f g : Expression)
  | scale (c : ℂ) (f : Expression)
  | attach (a : Slot) (f : Expression)

def Expression.eval {N : ℕ} (z : Fin N → ℂ) : Expression → ℂ
  | .one => 1
  | .add f g => f.eval z + g.eval z
  | .scale c f => c * f.eval z
  | .attach a f => f.eval z * powerSum a z

def Expression.mass : Expression → ℝ
  | .one => 1
  | .add f g => f.mass + g.mass
  | .scale c f => ‖c‖ * f.mass
  | .attach _ f => f.mass

def Expression.degree : Expression → ℕ
  | .one => 0
  | .add f g => max f.degree g.degree
  | .scale _ f => f.degree
  | .attach a f => f.degree + charge a

def Expression.factors : Expression → ℕ
  | .one => 0
  | .add f g => max f.factors g.factors
  | .scale _ f => f.factors
  | .attach _ f => f.factors + 1

theorem Expression.mass_nonneg (f : Expression) : 0 ≤ f.mass := by
  induction f with
  | one => exact zero_le_one
  | add f g a b => exact add_nonneg a b
  | scale c f a => exact mul_nonneg (norm_nonneg _) a
  | attach s f a => exact a

def Represents {N : ℕ} (F : (Fin N → ℂ) → ℂ) (m d : ℕ) (C : ℝ) : Prop :=
  ∃ f : Expression, (∀ z, f.eval z = F z) ∧ f.factors ≤ m ∧ f.degree ≤ d ∧ f.mass ≤ C

variable {N m n d e : ℕ} {c C : ℝ} {F G : (Fin N → ℂ) → ℂ}

theorem represents_one (N : ℕ) : Represents (fun _ : Fin N → ℂ => 1) 0 0 1 :=
  ⟨.one,fun _ => rfl,le_rfl,le_rfl,le_rfl⟩

theorem Represents.add (f : Represents F m d c) (g : Represents G m d C) :
    Represents (fun z => F z + G z) m d (c+C) := by
  obtain ⟨x,h,a,b,u⟩ := f
  obtain ⟨y,k,t,r,v⟩ := g
  exact ⟨.add x y,fun z => by rw [Expression.eval,h,k],max_le a t,max_le b r,add_le_add u v⟩

theorem Represents.scale (f : Represents F m d c) (a : ℂ) :
    Represents (fun z => a * F z) m d (‖a‖*c) := by
  obtain ⟨x,h,i,b,u⟩ := f
  exact ⟨.scale a x,fun z => by rw [Expression.eval,h],i,b,
    mul_le_mul_of_nonneg_left u (norm_nonneg _)⟩

theorem Represents.attach (f : Represents F m d c) (a : Slot) :
    Represents (fun z => F z * powerSum a z) (m+1) (d+charge a) c := by
  obtain ⟨x,h,i,b,u⟩ := f
  exact ⟨.attach a x,fun z => by rw [Expression.eval,h],Nat.add_le_add_right i _,
    Nat.add_le_add_right b _,u⟩

theorem Represents.relax (f : Represents F m d c) (a : m ≤ n) (b : d ≤ e) (k : c ≤ C) :
    Represents F n e C := by
  obtain ⟨x,h,i,t,u⟩ := f
  exact ⟨x,h,i.trans a,t.trans b,u.trans k⟩

theorem Represents.sub (f : Represents F m d c) (g : Represents G m d C) :
    Represents (fun z => F z-G z) m d (c+C) := by
  simpa only [norm_neg,norm_one,one_mul,neg_mul,sub_eq_add_neg] using
    f.add (g.scale (-1))

end Growth.ScalarGrid.Traces

end

/-! A factorial coefficient budget for the exclusion of repeated indices. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {N m d : ℕ}

theorem represent_constant (N : ℕ) (c : ℂ) (m d : ℕ) :
    Represents (fun _ : Fin N → ℂ => c) m d ‖c‖ := by
  simpa only [mul_one] using ((represents_one N).scale c).relax (Nat.zero_le m)
    (Nat.zero_le d) le_rfl

theorem represent_sum {ι : Type} (s : Finset ι) {F : ι → (Fin N → ℂ) → ℂ} {C : ι → ℝ}
    (u : ∀ i ∈ s, Represents (F i) m d (C i)) :
    Represents (fun z => ∑ i ∈ s, F i z) m d (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [norm_zero] using represent_constant N 0 m d
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (u i (mem_insert_self _ _)).add (ih fun j hj => u j (mem_insert_of_mem hj))

def budget (N m k : ℕ) : ℝ := (N:ℝ)^(m-k)*k.factorial

theorem budget_step {k : ℕ} (np : 0 < N) (h : k < m) :
    (N:ℝ)⁻¹*(budget N m k+k*budget N m k) = budget N m (k+1) := by
  have a : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr np).ne'
  rw [budget,budget,show m-k = m-(k+1)+1 by omega,pow_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem budget_stop (N m : ℕ) : budget N m m = m.factorial := by simp [budget]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem represent_empty (N : ℕ) (d : ι → Slot) :
    Represents (injectiveSum (N := N) ∅ d) 0 0 (budget N (Fintype.card ι) 0) := by
  have e : injectiveSum (N := N) ∅ d = fun _ => (N:ℂ)^Fintype.card ι := by
    funext z
    simp [injectiveSum,inc,mon]
  rw [e]
  simpa only [norm_pow,Complex.norm_natCast,budget,tsub_zero,Nat.factorial_zero,
    Nat.cast_one,mul_one] using represent_constant N ((N:ℂ)^Fintype.card ι) 0 0

end Growth.ScalarGrid.Traces

end
