/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesFinal

/-! The dimension cost cancels against the number of assignments. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {N k i : ℕ}

theorem count_assignments (k N : ℕ) : (assignments k N).card = N.descFactorial (k+1) := by
  classical
  let e : {x : Assignment k N // Function.Injective x} ≃ (Label k ↪ Fin N) :=
    ⟨fun x => ⟨x.1,x.2⟩,fun x => ⟨x,x.injective⟩,fun _ => rfl,fun _ => rfl⟩
  have u := Fintype.card_congr e
  have a : Fintype.card (Label k) = k+1 := by
    unfold Label
    rw [Fintype.card_option,Fintype.card_fin]
  rw [Fintype.card_subtype,Fintype.card_embedding_eq,Fintype.card_fin,a] at u
  exact u

theorem per_slot (e : k ≤ N) (p : i ≤ k) :
    (N+i)*(k-i) ≤ (k+1+i)*(N-i) := by
  have u : (k:ℤ) ≤ N := by exact_mod_cast e
  have a : (i:ℤ) ≤ k := by exact_mod_cast p
  have b : 0 ≤ (i:ℤ) := by positivity
  have q : ((N:ℤ)+i)*(k-i) ≤ (k+1+(i:ℤ))*(N-i) := by
    linarith only [u,a,mul_le_mul_of_nonneg_right u b]
  have r : ((N+i)*(k-i):ℕ) ≤ (k+1+i)*(N-i) := by
    zify [p,p.trans e]
    exact q
  exact r

theorem asc_desc (e : k ≤ N) :
    N.ascFactorial k ≤ N.descFactorial k * 2^(2*k) := by
  have h : N.ascFactorial k * k.descFactorial k ≤
      (k+1).ascFactorial k * N.descFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
      Nat.ascFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,← prod_mul_distrib,
      ← prod_mul_distrib]
    exact prod_le_prod fun i hi => per_slot e (mem_range.mp hi).le
  rw [Nat.descFactorial_self,Nat.ascFactorial_eq_factorial_mul_choose] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  calc
    _ ≤ _ := h
    _ ≤ (k.factorial * 2^(k+k)) * N.descFactorial k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [two_mul]; ring

end Growth.ScalarGrid.Traces

end

/-! The coefficient bound with one factor of the list dimension for each trace. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

def Expression.weight (m : ℝ) : Expression → ℝ
  | .one => 1
  | .add f g => f.weight m + g.weight m
  | .scale c f => ‖c‖ * f.weight m
  | .attach _ f => f.weight m * m

theorem Expression.weight_nonneg (f : Expression) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ f.weight m := by
  induction f with
  | one => exact zero_le_one
  | add f g a b => exact add_nonneg a b
  | scale c f a => exact mul_nonneg (norm_nonneg _) a
  | attach s f a => exact mul_nonneg a hm

def Weighted {N : ℕ} (F : (Fin N → ℂ) → ℂ) (m d : ℕ) (C : ℝ) : Prop :=
  ∃ f : Expression, (∀ z, f.eval z = F z) ∧ f.factors ≤ m ∧ f.degree ≤ d ∧ f.weight N ≤ C

variable {N m n d e : ℕ} {c C : ℝ} {F G : (Fin N → ℂ) → ℂ}

theorem weighted_one (N : ℕ) : Weighted (fun _ : Fin N → ℂ => 1) 0 0 1 :=
  ⟨.one,fun _ => rfl,le_rfl,le_rfl,le_rfl⟩

theorem Weighted.add (f : Weighted F m d c) (g : Weighted G m d C) :
    Weighted (fun z => F z + G z) m d (c+C) := by
  obtain ⟨x,h,a,b,u⟩ := f
  obtain ⟨y,k,t,r,v⟩ := g
  exact ⟨.add x y,fun z => by rw [Expression.eval,h,k],max_le a t,max_le b r,add_le_add u v⟩

theorem Weighted.scale (f : Weighted F m d c) (a : ℂ) :
    Weighted (fun z => a * F z) m d (‖a‖*c) := by
  obtain ⟨x,h,i,b,u⟩ := f
  exact ⟨.scale a x,fun z => by rw [Expression.eval,h],i,b,
    mul_le_mul_of_nonneg_left u (norm_nonneg _)⟩

theorem Weighted.attach (f : Weighted F m d c) (a : Slot) :
    Weighted (fun z => F z * powerSum a z) (m+1) (d+charge a) (c*N) := by
  obtain ⟨x,h,i,b,u⟩ := f
  exact ⟨.attach a x,fun z => by rw [Expression.eval,h],Nat.add_le_add_right i _,
    Nat.add_le_add_right b _,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)⟩

theorem Weighted.relax (f : Weighted F m d c) (a : m ≤ n) (b : d ≤ e) (k : c ≤ C) :
    Weighted F n e C := by
  obtain ⟨x,h,i,t,u⟩ := f
  exact ⟨x,h,i.trans a,t.trans b,u.trans k⟩

theorem Weighted.sub (f : Weighted F m d c) (g : Weighted G m d C) :
    Weighted (fun z => F z-G z) m d (c+C) := by
  simpa only [norm_neg,norm_one,one_mul,neg_mul,sub_eq_add_neg] using
    f.add (g.scale (-1))

end Growth.ScalarGrid.Traces

end

/-! An exact rising factorial bound for traces. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {N m d : ℕ}

theorem weighted_constant (N : ℕ) (c : ℂ) (m d : ℕ) :
    Weighted (fun _ : Fin N → ℂ => c) m d ‖c‖ := by
  simpa only [mul_one] using ((weighted_one N).scale c).relax (Nat.zero_le m)
    (Nat.zero_le d) le_rfl

theorem weighted_sum {ι : Type} (s : Finset ι) {F : ι → (Fin N → ℂ) → ℂ} {C : ι → ℝ}
    (u : ∀ i ∈ s, Weighted (F i) m d (C i)) :
    Weighted (fun z => ∑ i ∈ s, F i z) m d (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [norm_zero] using weighted_constant N 0 m d
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (u i (mem_insert_self _ _)).add (ih fun j hj => u j (mem_insert_of_mem hj))

def rising (N m k : ℕ) : ℝ := (N:ℝ)^(m-k)*(N.ascFactorial k)

theorem rising_step {k : ℕ} (np : 0 < N) (h : k < m) :
    (N:ℝ)⁻¹*(rising N m k*N+k*rising N m k) = rising N m (k+1) := by
  have a : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr np).ne'
  rw [rising,rising,show m-k = m-(k+1)+1 by omega,pow_succ, Nat.ascFactorial_succ]
  push_cast
  field_simp

theorem rising_stop (N m : ℕ) : rising N m m = N.ascFactorial m := by simp [rising]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem weighted_empty (N : ℕ) (d : ι → Slot) :
    Weighted (injectiveSum (N := N) ∅ d) 0 0 (rising N (Fintype.card ι) 0) := by
  have e : injectiveSum (N := N) ∅ d = fun _ => (N:ℂ)^Fintype.card ι := by
    funext z
    simp [injectiveSum,inc,mon]
  rw [e]
  simpa only [norm_pow,Complex.norm_natCast,rising,tsub_zero,Nat.ascFactorial_zero,
    Nat.cast_one,mul_one] using weighted_constant N ((N:ℂ)^Fintype.card ι) 0 0

end Growth.ScalarGrid.Traces

end

/-! Weighted inclusion and exclusion at fixed charge. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ℕ}

theorem weighted_injective (np : 0 < N) (s : Finset ι) (d : ι → Slot) :
    Weighted (injectiveSum (N := N) s d) s.card (size s d)
      (rising N (Fintype.card ι) s.card) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [card_empty,show size ∅ d = 0 by simp [size]]
    exact weighted_empty N d
  | @insert i s h ih =>
    let C := rising N (Fintype.card ι) s.card
    have a := (ih d).attach (d i)
    have u : ∀ j ∈ s, Weighted (injectiveSum (N := N) s (merge d j (d i)))
        (s.card+1) (size s d + charge (d i)) C := by
      intro j hj
      rw [← size_merge d hj (d i)]
      exact (ih _).relax (Nat.le_succ _) le_rfl le_rfl
    have b := weighted_sum (F := fun j => injectiveSum (N := N) s (merge d j (d i)))
      (C := fun _ => C) s u
    have e := (a.sub b).scale (N:ℂ)⁻¹
    have lt : s.card < Fintype.card ι := by
      have v := card_le_univ (insert i s)
      rwa [card_insert_of_notMem h] at v
    have nz : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    simp only [← insert_sum h,inv_mul_cancel_left₀ nz,norm_inv,Complex.norm_natCast,
      sum_const,nsmul_eq_mul,C,rising_step np lt] at e
    rw [card_insert_of_notMem h,show size (insert i s) d = size s d + charge (d i)
      by rw [size,sum_insert h,add_comm,size]]
    exact e

theorem weighted_power_sums (np : 0 < N) (d : ι → Slot) :
    Weighted (fun z : Fin N → ℂ => ∑ x : ι → Fin N, inc univ d x z)
      (Fintype.card ι) (size univ d) (N.ascFactorial (Fintype.card ι)) := by
  have h := weighted_injective np univ d
  rw [card_univ,rising_stop] at h
  exact h

end Growth.ScalarGrid.Traces

end

/-! Uniform weight of the average over distinct coordinates and an anchor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam (mass mass_nonneg)
open MvPolynomial

variable {k N : ℕ}

theorem weighted_monomials (np : 0 < N) (P : MvPolynomial (Pair k) ℂ) :
    Weighted (sampledSum (N := N) P) (k+1) (2*P.totalDegree) (mass P * N.ascFactorial (k+1)) := by
  rw [sampled_monomials,mass,sum_mul]
  apply weighted_sum
  intro d hd
  have e := weighted_injective np univ (encode d)
  rw [card_univ,rising_stop,encode_size] at e
  have c : Fintype.card (Label k) = k+1 := by
    unfold Label
    rw [Fintype.card_option,Fintype.card_fin]
  rw [c] at e
  exact (e.scale (P.coeff d)).relax le_rfl (Nat.mul_le_mul_left _ (le_totalDegree hd)) le_rfl

theorem weighted_average (h : k+1 ≤ N) (P : MvPolynomial (Pair k) ℂ) :
    Weighted (averaged (N := N) P) (k+1) (2*P.totalDegree) (mass P * 2^(2*(k+1))) := by
  have e := (weighted_monomials (by omega : 0 < N) P).scale (((assignments k N).card:ℂ)⁻¹)
  have u : (0:ℝ) < ↑(assignments k N).card := Nat.cast_pos.mpr (assignments_pos h)
  refine e.relax le_rfl le_rfl ?_
  rw [norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ u,count_assignments,
    mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  exact_mod_cast asc_desc h

end Growth.ScalarGrid.Traces

end
