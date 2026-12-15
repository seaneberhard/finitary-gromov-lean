import Vtlean
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# A nonvacuous check on the alternating group A₅

Elements of orders 2, 3 and 5 generate A₅. Their padded alphabet has
at most seven letters, so radius two cannot cover this group of order
sixty. Thus the ordinary log-log bound really applies at radius three.
The proof uses Cauchy's theorem and the simplicity of A₅.
-/

open scoped Pointwise
open Real Vtlean.NonVN Vtlean.FiniteSimple

namespace FiniteSimpleCheck

abbrev A := alternatingGroup (Fin 5)

theorem order_A : Nat.card A = 60 := by
  rw [nat_card_alternatingGroup]
  norm_num [Nat.factorial]

theorem simple_A : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
theorem nonabelian_A : ¬ IsMulCommutative A := by
  rw [alternatingGroup.isMulCommutative_iff_card_le_three]
  simp

private theorem order_dvd {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : x ∈ H) : orderOf x ∣ Nat.card H := by
  simpa only [← Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx⟩ : H)

theorem small_marking : ∃ S : Finset A, Subgroup.closure (S : Set A) = ⊤ ∧ S.card ≤ 3 := by
  classical
  let : IsSimpleGroup A := simple_A
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 (by rw [order_A]; decide)
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := A) 3 (by rw [order_A]; decide)
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G := A) 5 (by rw [order_A]; decide)
  let S : Finset A := {a,b,c}
  let H := Subgroup.closure (S : Set A)
  have ha' := order_dvd (H := H) (x := a) (Subgroup.subset_closure (by simp [S]))
  have hb' := order_dvd (H := H) (x := b) (Subgroup.subset_closure (by simp [S]))
  have hc' := order_dvd (H := H) (x := c) (Subgroup.subset_closure (by simp [S]))
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hc] at hc'
  have h30 : 30 ∣ Nat.card H :=
    (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd ha' hb') hc'
  have hlo := Nat.le_of_dvd Nat.card_pos h30
  have hi := H.index_mul_card
  rw [order_A] at hi
  have hn : H.index ≠ 0 := by
    intro h
    rw [h, zero_mul] at hi
    contradiction
  have hup := Nat.mul_le_mul_left H.index hlo
  rw [hi] at hup
  refine ⟨S,?_,?_⟩
  · change H = ⊤
    rcases (show H.index = 1 ∨ H.index = 2 by omega) with h | h
    · exact Subgroup.index_eq_one.mp h
    · apply (Subgroup.normal_of_index_eq_two h).eq_bot_or_eq_top.resolve_left
      intro hbot
      rw [hbot, Subgroup.card_bot] at hlo
      contradiction
  · exact (Finset.card_insert_le a {b,c}).trans (Nat.succ_le_succ
      ((Finset.card_insert_le b {c}).trans (by simp)))

private theorem small_ball {G : Type*} [Group G] (S : Finset G)
    (hk : S.card ≤ 3) : (ball S (↑(2:ℕ) : ℝ)).card ≤ 49 := by
  classical
  have hsize : (alphabet S).card ≤ 7 := by
    unfold alphabet
    have h := (Finset.card_insert_le 1 (S ∪ S⁻¹)).trans
      (Nat.succ_le_succ (Finset.card_union_le S S⁻¹))
    rw [Finset.card_inv] at h
    exact h.trans (by omega)
  rw [ball, Nat.floor_natCast]
  exact Finset.card_pow_le.trans ((Nat.pow_le_pow_left hsize 2).trans (by decide))

theorem large_diameter (S : Finset A) (hs : Subgroup.closure (S : Set A) = ⊤)
    (hk : S.card ≤ 3) : 3 ≤ (SimpleGraph.mulCayley (S : Set A)).diam := by
  have hball := small_ball S hk
  by_contra! h
  have hsub := ball_mono (S := S) (Nat.cast_le.mpr (Nat.le_of_lt_succ h))
  have hbad := (Finset.card_le_card hsub).trans hball
  rw [card_at_diam hs, order_A] at hbad
  contradiction

theorem A5_test :
    ∃ S : Finset A, Subgroup.closure (S : Set A) = ⊤ ∧ S.card ≤ 3 ∧
      3 ≤ (SimpleGraph.mulCayley (S : Set A)).diam ∧
      (3 : ℝ) ^ (exp (-9000000) * log 3 / (log (log 3))^4) ≤
        ((ball S 3).card : ℝ) ∧
      log ((SimpleGraph.mulCayley (S : Set A)).diam : ℝ) ≤
        exp 4500000 * √(log 60) * (log (exp 1 + log 60))^2 := by
  let : IsSimpleGroup A := simple_A
  obtain ⟨S,hs,hk⟩ := small_marking
  have hD := large_diameter S hs hk
  refine ⟨S,hs,hk,hD,?_,?_⟩
  · exact growth_loglog nonabelian_A hs le_rfl (by exact_mod_cast hD)
  · simpa only [order_A, Nat.cast_ofNat] using diameter_explicit nonabelian_A hs

/-- With every element as a generator, the only admissible radius is
one. This checks both closed endpoints in a concrete simple group. -/
theorem A5_complete :
    ∃ S : Finset A, Subgroup.closure (S : Set A) = ⊤ ∧ 1 ∈ S ∧
      (SimpleGraph.mulCayley (S : Set A)).diam = 1 ∧
      0 ≤ log ((ball S 1).card : ℝ) := by
  let : IsSimpleGroup A := simple_A
  let S := (Finset.univ : Finset A)
  have hs : Subgroup.closure (S : Set A) = ⊤ := by simp [S]
  have hd : (SimpleGraph.mulCayley (S : Set A)).diam = 1 := by
    rw [show (S : Set A) = Set.univ from Finset.coe_univ,
      SimpleGraph.mulCayley_univ, SimpleGraph.diam_top]
  refine ⟨S, hs, Finset.mem_univ _, hd, ?_⟩
  simpa using Vtlean.FiniteSimple.growth_explicit nonabelian_A hs
    (le_refl (1:ℝ)) (by rw [hd, Nat.cast_one])

/-- The maximum ranges over genuine generating sets, including a
marking for which the unsmoothed bound applies at radius three. -/
theorem A5_max :
    3 ≤ maxDiameter A ∧
      log (maxDiameter A : ℝ) ≤ exp 4500000 * √(log 60) * (log (exp 1 + log 60))^2 := by
  let : IsSimpleGroup A := simple_A
  obtain ⟨S,hs,hk⟩ := small_marking
  exact ⟨(large_diameter S hs hk).trans (diam_le_maxDiameter hs),
    by simpa only [order_A, Nat.cast_ofNat] using diameter_max nonabelian_A⟩

#check A5_max
#print axioms FiniteSimpleCheck.A5_max

#check A5_test
#check A5_complete
#print axioms FiniteSimpleCheck.A5_test
#print axioms FiniteSimpleCheck.A5_complete

end FiniteSimpleCheck
