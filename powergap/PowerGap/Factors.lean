/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.SolvableLinear

/-! For a finite soluble group, two successive factors of the derived
series after the first cannot both have prime order. This leads to
a bound on derived length in terms of the number of prime factors
of the group order, counted with multiplicity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical
open scoped commutatorElement

variable {G : Type} [Group G] {A B C : Subgroup G}

/-- A cyclic normal subgroup is centralized by the derived subgroup. -/
theorem central_of_cyclic [B.Normal] [IsCyclic B] :
    Subgroup.derivedSeries G 1 ≤ (conjugation B).ker := by
  apply commutator_le.mpr
  intro x _ y _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  apply (IsCyclic.mulAutMulEquiv B).injective
  rw [map_mul,map_mul,mul_comm]

/-- A cyclic factor followed by a cyclic normal subgroup gives
an abelian subgroup inside the first derived subgroup. -/
theorem abelian_step [B.Normal] [IsCyclic B]
    (da : A ≤ Subgroup.derivedSeries G 1) (prime : (B.relIndex A).Prime) :
    ⁅A,A⁆ ≤ ⊥ := by
  let T := B.subgroupOf A
  let f := QuotientGroup.mk' T
  let : Fact (B.relIndex A).Prime := ⟨prime⟩
  let : IsCyclic (A ⧸ T) := isCyclic_of_prime_card (p := B.relIndex A) (index_eq_card T).symm
  have z : f.ker ≤ center A := by
    rw [show f = QuotientGroup.mk' T from rfl,QuotientGroup.ker_mk']
    intro x hx
    exact mem_center_iff.mpr fun a => Subtype.ext (centralize (central_of_cyclic (B := B)
      (da a.property)) (show x.val ∈ B from hx))
  let : IsMulCommutative A := f.isMulCommutative_of_isCyclic_of_ker_le_center z
  apply commutator_le.mpr
  intro x hx y hy
  exact commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val
    (IsMulCommutative.is_comm.comm (⟨x,hx⟩ : A) ⟨y,hy⟩))

/-- This version applies directly to three consecutive derived terms. -/
theorem pair_not_prime [Finite G] [B.Normal] [C.Normal]
    (da : A ≤ Subgroup.derivedSeries G 1) (eq : B = ⁅A,A⁆) (cb : C ≤ B)
    (prime : (B.relIndex A).Prime) (prime' : (C.relIndex B).Prime) : False := by
  let q := QuotientGroup.mk' C
  have ker : q.ker = C := QuotientGroup.ker_mk' C
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective C
  let : (B.map q).Normal := Subgroup.Normal.map inferInstance q sur
  have size : Nat.card (B.map q) = C.relIndex B := by
    rw [← relIndex_ker,ker]
  let : Fact (C.relIndex B).Prime := ⟨prime'⟩
  let : IsCyclic (B.map q) := isCyclic_of_prime_card size
  have ba : B ≤ A := eq.le.trans (commutator_le_self A)
  have p : ((B.map q).relIndex (A.map q)).Prime := by
    rwa [relIndex_map_map,ker,sup_eq_left.mpr cb,sup_eq_left.mpr (cb.trans ba)]
  have h := abelian_step ((map_mono da).trans_eq (Subgroup.map_derivedSeries_eq sur 1)) p
  rw [← map_commutator,← eq] at h
  exact ((one_lt_card_iff_ne_bot _).mp (prime'.one_lt.trans_eq size.symm)) (le_bot_iff.mp h)

/-- Number of prime factors with multiplicity. -/
def weight (n : ℕ) := n.primeFactorsList.length

variable {a b i : ℕ}

theorem weight_mono (h : a ∣ b) (p : b ≠ 0) : weight a ≤ weight b :=
  (Nat.primeFactorsList_sublist_of_dvd h p).length_le

theorem weight_mul (ha : a ≠ 0) (hb : b ≠ 0) : weight (a*b) = weight a + weight b :=
  (Nat.perm_primeFactorsList_mul ha hb).length_eq.trans List.length_append

theorem weight_pos (high : 1 < a) : 1 ≤ weight a :=
  List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr high)

theorem prime_of_weight (high : 1 < a) (lo : weight a = 1) : a.Prime := by
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp lo
  have pr : p.Prime := Nat.prime_of_mem_primeFactorsList (n := a) (by simp [hp])
  have eq := Nat.prod_primeFactorsList (n := a) (by omega)
  rw [hp,List.prod_singleton] at eq
  exact eq ▸ pr

variable [Finite G]

theorem split_weight (lt : B < A) :
    1 < B.relIndex A ∧
      weight (B.relIndex A) + weight (Nat.card B) = weight (Nat.card A) := by
  have t := relIndex_mul_card B A
  rw [inf_eq_left.mpr lt.le] at t
  have nz : B.relIndex A ≠ 0 := left_ne_zero_of_mul (t.trans_ne Nat.card_pos.ne')
  have ne := relIndex_eq_one.not.mpr lt.not_ge
  exact ⟨by omega, (weight_mul nz Nat.card_pos.ne').symm.trans (congrArg weight t)⟩

theorem index_gain (lt : B < A) :
    1 + weight (Nat.card B) ≤ weight (Nat.card A) := by
  obtain ⟨hi,e⟩ := split_weight lt
  exact (Nat.add_le_add_right (weight_pos hi) _).trans_eq e

theorem pair_gain [B.Normal] [C.Normal]
    (da : A ≤ Subgroup.derivedSeries G 1) (eq : B = ⁅A,A⁆) (ba : B < A) (cb : C < B) :
    3 + weight (Nat.card C) ≤ weight (Nat.card A) := by
  obtain ⟨p,t⟩ := split_weight ba
  obtain ⟨q,s⟩ := split_weight cb
  have l := weight_pos p
  have r := weight_pos q
  by_contra bad
  exact pair_not_prime da eq cb.le (prime_of_weight p (by omega)) (prime_of_weight q (by omega))

variable [Group.IsSolvable G]

theorem weight_lower (n : ℕ) (ne : Subgroup.derivedSeries G n ≠ ⊥) :
    n + 1 + n/2 + weight (Nat.card (Subgroup.derivedSeries G (n+1))) ≤ weight (Nat.card G) := by
  let D := Subgroup.derivedSeries G
  have earlier {j k : ℕ} (h : j ≤ k) (t : D k ≠ ⊥) : D j ≠ ⊥ :=
    fun eq => t (le_bot_iff.mp ((Subgroup.derivedSeries_antitone G h).trans eq.le))
  have step (j : ℕ) (t : D j ≠ ⊥) : D (j+1) < D j :=
    Group.IsSolvable.commutator_lt_of_ne_bot t
  change n+1+n/2+weight (Nat.card (D (n+1))) ≤ _
  have first (t : D 0 ≠ ⊥) : 1 + weight (Nat.card (D 1)) ≤ weight (Nat.card G) := by
    have b := index_gain (step 0 t)
    rwa [show D 0 = ⊤ from rfl,card_top] at b
  induction n using Nat.twoStepInduction with
  | zero => exact first ne
  | one =>
    have a := first (earlier (by decide : 0 ≤ 1) ne)
    have b := index_gain (step 1 ne)
    omega
  | more n ih _ =>
    have p := earlier (Nat.le_succ (n+1)) ne
    have a := ih (earlier (show n ≤ n+2 by omega) ne)
    have b := pair_gain (A := D (n+1)) (B := D (n+2)) (C := D (n+2+1))
      (Subgroup.derivedSeries_antitone G (show 1 ≤ n+1 by omega)) rfl
      (step (n+1) p) (step (n+2) ne)
    omega

theorem image_weight {F : Type} [Group F] (f : G →* F)
    (small : weight (Nat.card f.range) ≤ i + i/2) :
    Subgroup.derivedSeries G i ≤ f.ker := by
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  have bound : Subgroup.derivedSeries f.range i ≤ ⊥ := by
    by_contra bad
    have low := weight_lower i (show Subgroup.derivedSeries f.range i ≠ ⊥ from fun e => bad e.le)
    omega
  have h := image_bound f.rangeRestrict bound
  intro x hx
  exact congrArg Subtype.val (show f.rangeRestrict x = 1 from h hx)

end BGT.Gap.Power.Length
