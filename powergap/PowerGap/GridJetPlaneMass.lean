/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetPlaneRoots

/-! Finite bounds for the number of close entries, including arbitrary sublists. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Farey

variable {I : Type} [Fintype I] {z : I → ℂ} {s r B A a b : ℕ} {ε : ℝ}

variable {L : ℕ} {w : I → ℂ}

theorem Controlled.count (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (short : 2*B ≤ A+1) (bp : 0 < B)
    (S : Finset I) (near : ∀ i ∈ S, A*‖z i ^ r-1‖ ≤ 1) :
    (S.card:ℝ)*B ≤ 4*((Fintype.card I:ℝ)+B*ε) := by
  have aux : ∑ _i ∈ S, ((B:ℝ)/2)^2 ≤ ∑ i, ‖geom B (z i ^ r)‖^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros;positivity))
    apply sum_le_sum
    intro i hi
    have eq : ‖z i ^ r‖ = 1 := by rw [norm_pow,c.unit,one_pow]
    exact pow_le_pow_left₀ (by positivity) (geom_lower (z i^r) eq (near i hi) short) _
  have t := aux.trans (c.energy free short)
  rw [sum_const,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < B)
  linarith only [t]

theorem Controlled.mass (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (S : Finset I) (ap : 0 < A)
    (room : 8*((Fintype.card I:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ)) :
    ∃ U ⊆ S, S.card ≤ 2*U.card ∧ ∀ i ∈ U, 1 ≤ A*‖z i ^ r-1‖ := by
  classical
  let B := (A+1)/2
  have bp : 0 < B := by unfold B;omega
  have fit : 2*B ≤ A+1 := by unfold B;omega
  let U := S.filter (fun i => 1 ≤ A*‖z i ^ r-1‖)
  have sub : U ⊆ S := filter_subset _ _
  refine ⟨U,sub,?_,fun _ i => (mem_filter.mp i).2⟩
  have m : ∀ i ∈ S \ U, A*‖z i ^ r-1‖ ≤ 1 := by
    intro i h
    obtain ⟨u,x⟩ := mem_sdiff.mp h
    exact le_of_not_ge (fun j => x (mem_filter.mpr ⟨u,j⟩))
  have k := c.count free fit bp _ m
  have a : (2:ℝ)*(S \ U).card ≤ S.card := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < B)
    unfold B at k ⊢
    linarith only [k,room]
  have n : 2*(S \ U).card ≤ S.card := by exact_mod_cast a
  rw [card_sdiff_of_subset sub] at n
  omega

theorem relative_gap (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (far : 1 ≤ A*‖u^r-1‖) (root : v^r = 1) (len : r ≤ L) :
    1 ≤ (A:ℝ)*L*‖u/v-1‖ := by
  have norm : ‖u/v‖ = 1 := by rw [norm_div,hu,hv,div_one]
  have s := telescope (u/v) norm r
  rw [div_pow,root,div_one] at s
  have h : (r:ℝ) ≤ L := by exact_mod_cast len
  rw [mul_assoc]
  exact far.trans (mul_le_mul_of_nonneg_left
    (s.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (Nat.cast_nonneg _))

theorem Controlled.distance (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (S : Finset I) (ap : 0 < A)
    (room : 8*((Fintype.card I:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (rp : 0 < r) (len : r ≤ L) (root : ∀ i ∈ S, w i ^ r = 1) :
    (S.card:ℝ) ≤ 2*((A:ℝ)*L)^2 * ∑ i ∈ S, ‖z i/w i-1‖^2 := by
  obtain ⟨U,sub,n,v⟩ := c.mass free S ap room
  have bound : (∑ _i ∈ U, (1:ℝ)) ≤ ∑ i ∈ S, ((A:ℝ)*L)^2 * ‖z i/w i-1‖^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity))
    apply sum_le_sum
    intro i hi
    have wr := root i (sub hi)
    have wh := Complex.norm_eq_one_of_pow_eq_one wr rp.ne'
    rw [← mul_pow]
    exact one_le_pow₀ (relative_gap _ _ (c.unit i) wh (v i hi) wr len)
  rw [← Finset.mul_sum] at bound
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  have t : (S.card:ℝ) ≤ 2*U.card := by exact_mod_cast n
  linarith only [bound,t]

end Growth.ScalarGrid.Farey

end

/-! Separation in a common grid, and the count of possible grids when the order ratios are small. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Farey

variable {I : Type} {z : I → ℂ} {s r B A a b : ℕ} {ε : ℝ}

variable {L J : ℕ} {w : I → ℂ}

theorem root_separation (u : ℂ) (sp : 0 < s) (root : u^s = 1) (diff : u ≠ 1) :
    1 ≤ ((2*s:ℕ):ℝ)*‖u-1‖ := by
  have k : geom s u = 0 := by
    unfold geom
    rw [geom_sum_eq diff s,root,sub_self,zero_div]
  by_contra! bad
  have h := geom_lower u (Complex.norm_eq_one_of_pow_eq_one root sp.ne') bad.le
    (show 2*s ≤ 2*s+1 by omega)
  rw [k,norm_zero] at h
  linarith only [h,(show (0:ℝ) < s by exact_mod_cast sp)]

def gap (w z : I → ℂ) (S : Finset I) := ∑ i ∈ S, ‖z i / w i-1‖^2

theorem flip (hw : ∀ i, ‖w i‖ = 1) (hz : ∀ i, ‖z i‖ = 1) (S : Finset I) :
    gap w z S = gap z w S := by
  apply sum_congr rfl
  intro i _
  have wn := norm_ne_zero_iff.mp (by rw [hw];norm_num : ‖w i‖ ≠ 0)
  have zn := norm_ne_zero_iff.mp (by rw [hz];norm_num : ‖z i‖ ≠ 0)
  rw [div_sub_one wn,div_sub_one zn,norm_div,norm_div,hw,hz,norm_sub_rev]

def mismatch (w z : I → ℂ) (S : Finset I) := S.filter (fun i => z i ≠ w i)

theorem common (S : Finset I) (sp : 0 < s) (hi : s ≤ L)
    (roots : ∀ i ∈ S, w i ^ s = 1 ∧ z i ^ s = 1) :
    ((mismatch w z S).card:ℝ) ≤ 4*(L:ℝ)^2 * gap w z S := by
  have bound : (∑ _i ∈ mismatch w z S, (1:ℝ)) ≤
      ∑ i ∈ S, (4*(L:ℝ)^2)*‖z i/w i-1‖^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => z i ≠ w i) S) (by intros;positivity))
    apply sum_le_sum
    intro i hi'
    obtain ⟨mem,diff⟩ := mem_filter.mp hi'
    obtain ⟨left,right⟩ := roots i mem
    have wn : w i ≠ 0 := by
      intro eq
      rw [eq,zero_pow sp.ne'] at left
      exact zero_ne_one left
    have near := root_separation (z i/w i) sp (by rw [div_pow,right,left,div_one])
      (by exact fun h => diff ((div_eq_one_iff_eq wn).mp h))
    push_cast at near
    have v : (2:ℝ)*s ≤ 2*L := by exact_mod_cast Nat.mul_le_mul_left 2 hi
    have t := near.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))
    rw [show 4*(L:ℝ)^2 = (2*L:ℝ)^2 by ring,← mul_pow]
    exact one_le_pow₀ t
  rw [← Finset.mul_sum] at bound
  simpa only [gap,sum_const,nsmul_eq_mul,mul_one] using bound

def candidateOrders (r L A : ℕ) := (range (L+1)).filter
    (fun s => 0 < s ∧ s / Nat.gcd r s ≤ A)

def divisors (r : ℕ) := (range (r+1)).filter (fun d => d ∣ r)

theorem order_count (rp : 0 < r) (L A : ℕ) :
    (candidateOrders r L A).card ≤ (divisors r).card * A := by
  let f : ℕ → ℕ × ℕ := fun s => (r.gcd s,s / r.gcd s-1)
  have pos : ∀ s ∈ candidateOrders r L A, 0 < s/r.gcd s := by
    intro s hs
    have sp := (mem_filter.mp hs).2.1
    exact Nat.div_pos (Nat.le_of_dvd sp (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_left _ rp)
  have maps : ∀ s ∈ candidateOrders r L A, f s ∈ (divisors r) ×ˢ range A := by
    intro s hs
    have d := Nat.gcd_dvd_left r s
    have u := Nat.le_of_dvd rp d
    have h := (mem_filter.mp hs).2.2
    have m := pos s hs
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show r.gcd s < r+1 by omega),d⟩,mem_range.mpr
      (show s/r.gcd s-1 < A by omega)⟩
  have recov : ∀ s ∈ candidateOrders r L A, (f s).1*((f s).2+1) = s := by
    intro s hs
    have k := pos s hs
    change r.gcd s*(s/r.gcd s-1+1) = s
    rw [Nat.sub_add_cancel k,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have sub : Set.InjOn f (candidateOrders r L A) := by
    intro x hx y hy eq
    exact (recov x hx).symm.trans ((congrArg (fun v : ℕ × ℕ => v.1*(v.2+1)) eq).trans
      (recov y hy))
  have t := card_le_card_of_injOn f maps sub
  simpa only [card_product,card_range] using t

end Growth.ScalarGrid.Farey

end

/-! An exhaustive finite alternative for two lists, with an explicit common-divisor filter. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Farey

variable {I : Type} [Fintype I] {z : I → ℂ} {s r B A a b : ℕ} {ε : ℝ}

open Polynomial
variable {w : I → ℂ} {L J : ℕ}

def HasFactor (r L A d J : ℕ) (w : ℂ) : Prop :=
    ∃ Q : ℂ[X], weight Q = 1 ∧ Q.eval w = 1 ∧
      (Q.natDegree:ℝ) ≤ 4*(J+1:ℝ)*L*A*(1+Real.log ((↑(min A (L/d)) : ℝ)^2)) ∧
      ∀ s : ℕ, 0 < s → s ≤ L → Nat.gcd r s = d → s/d ≤ A →
        ∀ z : ℂ, z^s = 1 → (X-C z)^(J+1) ∣ Q

theorem alternative (cw : Controlled r w ε) (cz : Controlled s z ε)
    (S : Finset I) (rl : r ≤ L) (sl : s ≤ L) (ap : 0 < A)
    (room : 8*((Fintype.card I:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (budget : S.card ≤ A^2 * J) :
    let d := Nat.gcd r s
    (S.card:ℝ) ≤ 4*((A:ℝ)*L)^2 * gap w z S ∨
    (s/d ≤ A ∧ r/d ≤ A ∧
      ((∃ i ∈ S, w i ^ d ≠ 1 ∧ HasFactor r L A d J (w i)) ∨
       (s ∈ candidateOrders r L A ∧ (∀ i ∈ S, w i ^ s = 1 ∧ z i ^ s = 1) ∧
        (mismatch w z S).card ≤ J))) := by
  have far : (S.card:ℝ) ≤ 2*((A:ℝ)*L)^2 * gap w z S →
      (S.card:ℝ) ≤ 4*((A:ℝ)*L)^2 * gap w z S := by
    intro k
    linarith only [k,(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  dsimp only
  rcases lt_or_ge A (s / r.gcd s) with t|t
  · rw [Nat.gcd_comm] at t
    exact Or.inl (far (cz.distance t S ap room cw.pos rl (fun i _ => cw.root i)))
  rcases lt_or_ge A (r / r.gcd s) with u|u
  · left
    apply far
    rw [flip cw.unit cz.unit]
    exact cw.distance u S ap room cz.pos sl (fun i _ => cz.root i)
  by_cases n : ∃ i ∈ S, w i ^ r.gcd s ≠ 1
  · obtain ⟨i,hi,off⟩ := n
    exact Or.inr ⟨t,u,Or.inl ⟨i,hi,off,off_grid cw.pos rl (cw.root i) (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_left _ cw.pos) u off J⟩⟩
  have together : ∀ i ∈ S, w i ^ s = 1 ∧ z i ^ s = 1 := by
    intro i hi
    have wp : w i ^ r.gcd s = 1 := by
      by_contra bad
      exact n ⟨i,hi,bad⟩
    exact ⟨(pow_gcd_eq_one.mp wp).2,cz.root i⟩
  rcases le_total (mismatch w z S).card J with j|j
  · have cover : s ∈ candidateOrders r L A :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),cz.pos,t⟩
    exact Or.inr ⟨t,u,Or.inr ⟨cover,together,j⟩⟩
  · left
    have c : (S.card:ℝ) ≤ (A:ℝ)^2 * (mismatch w z S).card := by
      exact_mod_cast budget.trans (Nat.mul_le_mul_left _ j)
    have m := mul_le_mul_of_nonneg_left (common S cz.pos sl together) (sq_nonneg (A:ℝ))
    linarith only [m,c]

end Growth.ScalarGrid.Farey

end
