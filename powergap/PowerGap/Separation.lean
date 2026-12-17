/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PrimeActions
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! One exponent suffices to separate every element of a finitely
generated abelian group by varying the prime. The exponent is not
required to be bounded in terms of the number of generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open BGT.Layers Finset Submodule
open scoped Pointwise commutatorElement

variable {A : Type} [AddCommGroup A] [Module.Finite ℤ A]

private theorem divisible_int (x : ℤ)
    (all : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x) : x = 0 := by
  by_contra ne
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (x.natAbs+1)
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr (all p prime))
  rw [Int.natAbs_natCast] at le
  omega

theorem uniform_separation (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ k, ∀ x : A, (∀ p : ℕ, p.Prime → x ∈ powers A p k) → x = 0 := by
  classical
  let : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n,ι,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let k := univ.sup e + 1
  refine ⟨k,?_⟩
  intro x all
  apply f.injective
  rw [map_zero]
  apply Prod.ext
  · apply Finsupp.ext
    intro i
    change (f x).1 i = 0
    apply divisible_int
    intro q hq
    obtain ⟨y,_,h⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (all q hq)
    rw [← h,map_zsmul,Prod.smul_fst,Finsupp.smul_apply,zsmul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (show k ≠ 0 by unfold k; omega)) _
  apply DFinsupp.ext
  intro i
  change (f x).2 i = 0
  obtain ⟨y,_,h⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (all _ (hp i))
  have le : e i ≤ k := (le_sup (f := e) (mem_univ i)).trans (Nat.le_succ _)
  have z : ((↑((p i)^k)) : ZMod (p i^e i)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ le)
  rw [← h,map_zsmul,Prod.smul_snd,DFinsupp.smul_apply,zsmul_eq_mul,← Nat.cast_pow,
    Int.cast_natCast,z,zero_mul]

theorem zero_of_prime_powers (x : A)
    (all : ∀ p : ℕ, p.Prime → ∀ k, x ∈ powers A p k) : x = 0 := by
  obtain ⟨k,h⟩ := uniform_separation A
  exact h x fun p hp => all p hp k

end BGT.Gap.Power
