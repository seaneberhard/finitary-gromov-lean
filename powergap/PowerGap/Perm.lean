/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- Adapted from Anish Gupta’s GrowthGap.Solvable{Layers,Flag,Elementary,Index,Perm}
(revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5, Apache-2.0).
The dimensional induction and its numerical budgets have been modified. -/
module
public import PowerGap.Fee

/-! The dimension induction for finite soluble linear groups. The count of
automorphisms is strict since the zero map is not an automorphism. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical

/-- The induction hypothesis covers arbitrary fields. -/
def Earlier (n : ℕ) : Prop :=
  ∀ {K G V : Type} [Field K] [Group G] [Finite G] [Group.IsSolvable G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V),
    finrank K V < n → Subgroup.derivedSeries G (fee (finrank K V)) ≤ ρ.ker

section Flag
variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : Representation K G V} {n : ℕ}

theorem Earlier.mono (h : Earlier n) {k : ℕ} (le : k ≤ n) : Earlier k :=
  fun τ lt => h τ (lt.trans_le le)

theorem Earlier.half (h : Earlier n) (two : 2 ≤ n) [Finite G] [Group.IsSolvable G]
    (τ : Representation K G V) (size : 2*finrank K V ≤ n) :
    Subgroup.derivedSeries G (fee n - 2) ≤ τ.ker := by
  have b := fee_double two size
  exact (Subgroup.derivedSeries_antitone G (by omega : fee (finrank K V) ≤ fee n - 2)).trans
    (h τ (by omega))

def CoreBound (G K : Type) [Group G] [Field K] (n : ℕ) : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (τ : Representation K G U), finrank K U ≤ n → SimpleSpace τ →
    Subgroup.derivedSeries G (fee (finrank K U) - 2) ≤ τ.ker

theorem by_flag [Finite G] [Group.IsSolvable G] (ρ : Representation K G V)
    (sm : Earlier (finrank K V)) (mid : CoreBound G K (finrank K V)) :
    Subgroup.derivedSeries G (fee (finrank K V)) ≤ ρ.ker := by
  by_cases two : 2 ≤ finrank K V
  case neg =>
    apply (Subgroup.derivedSeries_antitone G (Nat.sub_le _ 2)).trans
    apply mid ρ le_rfl
    intro W _ nz
    by_contra no
    have low := Submodule.finrank_eq_zero.not.mpr nz
    have high := Submodule.finrank_lt no
    omega
  obtain ⟨W,s,le,max⟩ := half_space ρ
  have size := W.finrank_quotient_add_finrank
  obtain ⟨Y,t,nz,simple⟩ := simple_subspace s.factor (by omega)
  have small := upper_small s max t nz
  have dim := Y.finrank_le.trans (show finrank K (V ⧸ W) ≤ finrank K V by omega)
  let i := fee (finrank K V)-2
  have step : Subgroup.derivedSeries G (i+1) ≤ s.factor.ker :=
    t.bound ((Subgroup.derivedSeries_antitone G (Nat.sub_le_sub_right (fee_mono dim) _)).trans
      (mid _ dim simple)) (sm.half two _ small)
  have done := s.bound ((Subgroup.derivedSeries_antitone G (Nat.le_succ i)).trans
    (sm.half two _ le)) step
  exact (Subgroup.derivedSeries_antitone G (by unfold i fee; omega : i+1+1 ≤ fee (finrank K V))).trans done

end Flag

section Actions
open scoped IsMulCommutative
variable {p : ℕ}

theorem strict_auto {E : Type} [CommGroup E] [Finite E] [Fact p.Prime]
    [Module (ZMod p) (Additive E)] (big : 1 < Nat.card E) :
    Nat.card (MulAut E) < Nat.card E ^ finrank (ZMod p) (Additive E) := by
  let : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive E)
  let F := fun a : MulAut E => fun i => (autoLinear p a (b i)).toMul
  have inj : Function.Injective F := by
    intro x y eq
    apply auto_injective (p := p)
    apply b.ext
    intro i
    exact congrArg Additive.ofMul (congrFun eq i)
  have miss : ¬Function.Surjective F := by
    intro sur
    obtain ⟨a,ha⟩ := sur (fun _ => (1:E))
    have zero : autoLinear p a = 0 := by
      apply b.ext
      intro i
      exact congrArg Additive.ofMul (congrFun ha i)
    have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp big
    obtain ⟨x,hx⟩ := exists_ne (1:E)
    apply hx
    apply a.injective
    rw [map_one]
    exact congrArg (fun f : End (ZMod p) (Additive E) => (f (Additive.ofMul x)).toMul) zero
  let := Fintype.ofFinite (MulAut E)
  let := Fintype.ofFinite E
  have lt : Nat.card (MulAut E) < Nat.card (Fin (finrank (ZMod p) (Additive E)) → E) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective F inj miss
  simpa only [Nat.card_fun,Nat.card_fin] using lt

private theorem elementary_step_mod {E : Type} [CommGroup E] [Finite E]
    [Fact p.Prime] [Module (ZMod p) (Additive E)] (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) < Nat.card E ^ r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Earlier n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (fee r) ≤ f.ker := by
  have : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let r := finrank (ZMod p) (Additive E)
  have size : Nat.card E = p^r := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive E)
    rw [Nat.card_congr (Additive.ofMul : E ≃ Additive E),e,Nat.card_eq_fintype_card,ZMod.card]
  have pos : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [size,e,pow_zero] at big; omega)
  refine ⟨r,pos,size,strict_auto (p := p) big,?_⟩
  intro H _ _ _ n h lt f g hg
  have b : Subgroup.derivedSeries H (fee r) ≤ (autoRep p f).ker :=
    h (autoRep p f) lt
  have t := b hg
  exact auto_injective (p := p) (show autoLinear p (f g) = autoLinear p (1 : MulAut E) from t)

theorem elementary_step {E : Type} [Group E] [Finite E] [IsMulCommutative E]
    (hp : p.Prime) (exp : ∀ x : E, x^p = 1) (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) < Nat.card E ^ r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Earlier n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (fee r) ≤ f.ker := by
  have : Fact p.Prime := ⟨hp⟩
  let m : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule
    (n := p) (G := Additive E)
    (fun x => Additive.toMul.injective (by simpa [toMul_nsmul] using exp x.toMul))
  exact @elementary_step_mod p E IsMulCommutative.instCommGroup _ _ m big

end Actions

section Permutations
variable {G F : Type} [Group G] [Group F] {H J : Subgroup G} {n : ℕ}

theorem Earlier.index (s : Earlier n) [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (lt : H.index < n) :
    Subgroup.derivedSeries G (fee H.index) ≤ H := by
  let := Fintype.ofFinite (G ⧸ H)
  let ρ := Representation.ofMulAction ℚ G (G ⧸ H)
  have e : finrank ℚ (MonoidAlgebra ℚ (G ⧸ H)) = H.index := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ : MonoidAlgebra ℚ (G ⧸ H) ≃ₗ[ℚ] ((G ⧸ H) →₀ ℚ)).finrank_eq,
      finrank_finsupp,finrank_self,mul_one,index_eq_card,Nat.card_eq_fintype_card]
  have b := s ρ (e.trans_lt lt)
  rw [e] at b
  intro x hx
  let o := QuotientGroup.mk (s := H) 1
  have eq := ker_iff.mp (b hx) (MonoidAlgebra.single o 1)
  rw [show ρ = Representation.ofMulAction ℚ G (G ⧸ H) from rfl,
    Representation.ofMulAction_single] at eq
  have t : x • o = o := by
    by_contra ne
    have h := congrArg (fun f => MonoidAlgebra.coeff f o) eq
    simp [MonoidAlgebra.coeff_single, ne] at h
  have u := QuotientGroup.eq.mp (show QuotientGroup.mk (s := H) 1 =
    QuotientGroup.mk (s := H) (x*1) from t.symm)
  simpa using u

end Permutations

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G} {n d : ℕ}

theorem primitive_case (max : IsCoatom H) (core : H.normalCore = ⊥) :
    ∃ r : ℕ, 0 < r ∧ 2^r ≤ H.index ∧ ∀ {n}, Earlier n → r < n →
      Subgroup.derivedSeries G (fee r + 1) ≤ H := by
  have : Nontrivial G := by
    by_contra! h
    exact max.1 (Subsingleton.elim _ _)
  obtain ⟨p,E,hp,n,nt,ab,ex⟩ := elementary_normal G
  have ne := E.nontrivial_iff_ne_bot.mp nt
  have all : E ⊔ H = ⊤ := by
    apply max.2
    exact le_sup_right.lt_of_not_ge (fun le => ne (le_bot_iff.mp
      ((normal_le_normalCore.mpr (le_sup_left.trans le)).trans core.le)))
  have big := (one_lt_card_iff_ne_bot E).mpr ne
  obtain ⟨r,hr,sz,_,act⟩ := elementary_step hp ex big
  refine ⟨r,hr,(Nat.pow_le_pow_left hp.two_le r).trans
    (sz.ge.trans (regular_size all core)),?_⟩
  intro m sm lt
  have l := act sm lt (conjugation E)
  exact (commutator_mono l l).trans (regular_comm all)

theorem maximal_case (max : IsCoatom H) :
    ∃ r : ℕ, 0 < r ∧ 2^r ≤ H.index ∧ ∀ {n}, Earlier n → r < n →
      Subgroup.derivedSeries G (fee r + 1) ≤ H := by
  obtain ⟨F,group,q,K,sur,e,size,co,core⟩ := primitive_quotient max
  let : Finite F := Finite.of_surjective q sur
  let : Group.IsSolvable F := Group.isSolvable_of_surjective sur
  obtain ⟨r,hr,sz,h⟩ := primitive_case co core
  refine ⟨r,hr,sz.trans_eq size.symm,?_⟩
  intro n sm lt x hx
  rw [e]
  exact h sm lt (Subgroup.map_derivedSeries_le_derivedSeries q _ (mem_map_of_mem q hx))

theorem Earlier.stabilizer (sm : Earlier n) (ne : H ≠ ⊤)
    (pos : 0 < d) (size : H.index*d ≤ n) :
    ∃ i, Subgroup.derivedSeries G i ≤ H ∧ i + fee d + 2 ≤ fee n := by
  obtain ⟨J,sub,max⟩ := next_overgroup ne
  obtain ⟨r,hr,sz,h⟩ := maximal_case max
  let b := J.index
  let t := (H.subgroupOf J).index
  have bp : 0 < b := Nat.pos_of_ne_zero J.index_ne_zero_of_finite
  have eq : b*t = H.index := (mul_comm _ _).trans (relIndex_mul_index sub.le)
  have bd : b*t*d ≤ n := by rw [eq]; exact size
  have big := (Nat.le_mul_of_pos_right (b*t) pos).trans bd
  have tp : 1 < t := one_lt_index_of_ne_top max.1
  have lb : b < n :=
    (lt_mul_of_one_lt_right bp tp).trans_le big
  have lr : r < n := by
    have e := (Nat.le_log_of_pow_le (by decide : 1 < 2) sz).trans_lt
      (Nat.log_lt_self 2 (show t ≠ 0 by omega))
    exact e.trans_le ((Nat.le_mul_of_pos_left _ bp).trans big)
  refine ⟨fee b + (fee r + 1),?_,?_⟩
  · have m := restrict_derived (sm.index J lb) (fee r+1)
    exact m.trans ((map_mono (h sm lr)).trans (map_subgroupOf_eq_of_le sub.le).le)
  rw [← Nat.add_assoc]
  exact orbit_fee bp hr pos sz bd

end BGT.Gap.Power.Length
