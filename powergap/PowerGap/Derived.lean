/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Normal
public import GrowthGap.PolynomialSeries

/-! Generating all early derived groups with a common budget. Short
conjugators always come from the original marking. The cost at step k
is bounded by 2m·4^k, including the additive cost of all conjugations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Walks Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {m D k L t : ℕ}

theorem derived_generators (s : Alphabet S) (mp : 1 ≤ m)
    (room : (2*m*4^k)*m+3 ≤ D) (cap : (S^D).card < 2^m*S.card) :
    ∃ j : ℕ, 1 ≤ j ∧ j+m ≤ 2*m*4^k ∧
      ∃ X : Finset G, Alphabet X ∧ X ⊆ S^j ∧ gen X = derivedAt (gen S) k := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨1,le_rfl,by omega,S,s,by rw [pow_one],rfl⟩
  | succ k ih =>
    have cost : 2*m*4^k ≤ 2*m*4^(k+1) := by gcongr; norm_num
    obtain ⟨j,jp,small,X,x,xs,e⟩ :=
      ih ((Nat.add_le_add_right (Nat.mul_le_mul_right m cost) _).trans room)
    have norm : gen S ≤ Subgroup.normalizer (gen X) := by
      rw [e]
      exact derivedAt_norm Subgroup.le_normalizer k
    let w := 2*m+(2*j+2*j)
    have fit : w+m ≤ 2*m*4^(k+1) := by
      rw [pow_succ,← mul_assoc]
      unfold w
      omega
    have high : w*m+3 ≤ D :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right m (by omega : w ≤ 2*m*4^(k+1))) _).trans room
    refine ⟨w,by unfold w; omega,fit,_,section_alpha s ⁅gen X,gen X⁆ w,
      fun _ hz => (section_spec.mp hz).1,?_⟩
    rw [commutator_generators s x x xs xs norm norm (by omega) high cap,e,derivedAt]

/-- This is the nonmetric series. A finite bottom need not have small
diameter, and an arbitrary finite-by-nilpotent bottom also works. -/
theorem derived_series (s : Alphabet S) (mp : 1 ≤ m)
    (room : (2*m*4^k)*m+3 ≤ D) (cap : (S^D).card < 2^m*S.card)
    (low : FiniteDown (derivedAt (gen S) k)) (fit : 2*m*4^k ≤ L) :
    ∃ n, ShortSeries (S^L) n (gen S) := by
  have choose (i : ℕ) (hi : i ≤ k) :
      ∃ X ⊆ S^L, gen X = derivedAt (gen S) i := by
    have e : 2*m*4^i ≤ 2*m*4^k := by gcongr
    obtain ⟨j,_,sz,X,_,xs,h⟩ := derived_generators s mp
      ((Nat.add_le_add_right (Nat.mul_le_mul_right m e) _).trans room) cap
    exact ⟨X,xs.trans (pow_subset_pow_right s.unit (by omega)),h⟩
  have climb (i : ℕ) (hi : i ≤ k)
      (prev : ∃ n, ShortSeries (S^L) n (derivedAt (gen S) i)) :
      ∃ n, ShortSeries (S^L) n (gen S) := by
    induction i with
    | zero => exact prev
    | succ i ih =>
      obtain ⟨X,xs,hx⟩ := choose i (by omega)
      obtain ⟨Y,ys,hy⟩ := choose (i+1) hi
      obtain ⟨n,up⟩ := prev
      rw [← hy] at up
      apply ih (by omega)
      rw [← hx]
      refine ⟨n+1,up.abelian xs ys ?_ ?_⟩ <;> rw [hx,hy,derivedAt]
      exact commutator_le_self _
  obtain ⟨X,xs,e⟩ := choose k le_rfl
  apply climb k le_rfl
  rw [← e] at low ⊢
  exact ⟨0,.start xs low⟩

/-- A budget for the nonmetric series after grouping a fixed number of
letters into one. Here q is both the new generator radius and the rank
parameter. -/
theorem derived_budget {q b : ℕ} (s : Alphabet S)
    (mp : 1 ≤ m) (qp : 2 ≤ q) (bp : 1 ≤ b) (rad : 2^m ≤ q^q)
    (room : b*(50*m*q^3) ≤ D) (cap : (S^D).card < 2^m*S.card) :
    Budget (S^b) q q m (50*m*q^3) := by
  have p : 0 < q := by omega
  have x : 1 ≤ q := p
  have y : q ≤ q^2 := Nat.le_self_pow (by decide) q
  have z : q^2 ≤ q^3 := Nat.pow_le_pow_right p (by decide)
  have u : q^3 ≤ m*q^3 := Nat.le_mul_of_pos_left _ mp
  have v : m*q ≤ m*q^3 := Nat.mul_le_mul_left _ (y.trans z)
  refine ⟨s.power _,qp,p,?_,rad,?_,?_⟩
  · rw [← pow_mul]
    have grow : S ⊆ S^b := fun _ hx => in_power s.unit hx bp
    exact (card_le_card (pow_subset_pow_right s.unit room)).trans_lt
      (cap.trans_le (Nat.mul_le_mul_left _ (card_le_card grow)))
  · linarith only [x,y,z,u]
  · linarith only [x,y,z,u,v]

/-- The finite-by-nilpotent terminal condition allows unbounded finite
layers, even if the given marking has no short representatives for them. -/
theorem finite_down_test (s : Alphabet S) (tp : 1 ≤ t)
    (room : 100*t^2*4^k*(2^t)^4 ≤ D)
    (cap : (S^D).card < 2^(t*2^t)*S.card)
    (low : FiniteDown (derivedAt (gen S) k)) :
    PowerRank (gen S) (2^t) ∧ Virtual (gen S) := by
  let m := t*2^t
  let q := 2^t
  let b := 2*t*4^k
  have qp : 2 ≤ q := by
    unfold q
    simpa using (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) tp)
  have mp : 1 ≤ m := by change 0 < m; unfold m; positivity
  have bp : 1 ≤ b := by change 0 < b; unfold b; positivity
  have rad : 2^m ≤ q^q := by unfold q m; rw [pow_mul]
  have cost : b*(50*m*q^3) ≤ D := by
    apply le_trans _ room
    unfold b m q
    exact le_of_eq (by ring)
  have h : 2*m*4^k = b*q := by unfold b m q; ring
  have fit : (2*m*4^k)*m+3 ≤ D := by
    rw [h]
    have l : b*q*m ≤ b*m*q^3 := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) q)
    have o : 1 ≤ b*m*q^3 := by change 0 < b*m*q^3; positivity
    apply le_trans _ cost
    linarith only [l,o]
  obtain ⟨n,series⟩ := derived_series s mp fit cap low h.le
  rw [pow_mul] at series
  obtain ⟨i,hi,_,rk,v⟩ := (derived_budget s mp qp bp rad cost cap).lift series
  exact ⟨rk.mono hi,v⟩

end BGT.Gap.Power
