/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- Adapted from Anish Gupta’s GrowthGap.Solvable{Layers,Flag,Elementary,Index,Perm}
(revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5, Apache-2.0).
The dimensional induction and its numerical budgets have been modified. -/
module
public import PowerGap.Fee

/-! The dimension induction for finite soluble linear groups. The two
induction hypotheses separate arbitrary and irreducible actions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical

structure Earlier (n : ℕ) : Prop where
  all : ∀ {K G V : Type} [Field K] [Group G] [Finite G] [Group.IsSolvable G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V),
    finrank K V < n → Subgroup.derivedSeries G (fee (finrank K V)) ≤ ρ.ker
  simple : ∀ {K G V : Type} [Field K] [IsAlgClosed K] [Group G] [Finite G]
    [Group.IsSolvable G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V), finrank K V < n → SimpleSpace ρ →
    Subgroup.derivedSeries G (fee (finrank K V) - 2) ≤ ρ.ker

section Flag
variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : Representation K G V} {n : ℕ}

theorem Earlier.mono (h : Earlier n) {k : ℕ} (le : k ≤ n) : Earlier k :=
  ⟨fun τ lt => h.all τ (lt.trans_le le),fun τ lt => h.simple τ (lt.trans_le le)⟩

theorem Earlier.half (h : Earlier n) (two : 2 ≤ n) [Finite G] [Group.IsSolvable G]
    (τ : Representation K G V) (size : 2*finrank K V ≤ n) :
    Subgroup.derivedSeries G (fee n - 2) ≤ τ.ker := by
  have b := fee_double two size
  exact (Subgroup.derivedSeries_antitone G (by omega : fee (finrank K V) ≤ fee n - 2)).trans
    (h.all τ (by omega))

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

private theorem elementary_step_mod {E : Type} [CommGroup E] [Finite E]
    [Fact p.Prime] [Module (ZMod p) (Additive E)] (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) ∣ matrixOrder p r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Earlier n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (fee r) ≤ f.ker := by
  have : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let r := finrank (ZMod p) (Additive E)
  have size : Nat.card E = p^r := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive E)
    rw [Nat.card_congr (Additive.ofMul : E ≃ Additive E),e,Nat.card_eq_fintype_card,ZMod.card]
  have pos : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [size,e,pow_zero] at big; omega)
  refine ⟨r,pos,size,auto_dvd (p := p),?_⟩
  intro H _ _ _ n h lt f g hg
  have b : Subgroup.derivedSeries H (fee r) ≤ (autoRep p f).ker :=
    h.all (autoRep p f) lt
  have t := b hg
  exact auto_injective (p := p) (show autoLinear p (f g) = autoLinear p (1 : MulAut E) from t)

theorem elementary_step {E : Type} [Group E] [Finite E] [IsMulCommutative E]
    (hp : p.Prime) (exp : ∀ x : E, x^p = 1) (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) ∣ matrixOrder p r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Earlier n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (fee r) ≤ f.ker := by
  have : Fact p.Prime := ⟨hp⟩
  let m : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule
    (n := p) (G := Additive E)
    (fun x => Additive.toMul.injective (by simpa [toMul_nsmul] using exp x.toMul))
  exact @elementary_step_mod p E IsMulCommutative.instCommGroup _ _ m big

end Actions

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G} {n d : ℕ}

theorem primitive_case (max : IsCoatom H) (core : H.normalCore = ⊥) :
    ∀ {n}, Earlier n → H.index ≤ n → Subgroup.derivedSeries G (deg H.index) ≤ H := by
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
  obtain ⟨r,hr,sz,aut,act⟩ := elementary_step hp ex big
  have bound := regular_size all core
  have small := (Nat.pow_le_pow_left hp.two_le r).trans (sz.ge.trans bound)
  intro m sm lt
  by_cases four : 4 ≤ H.index
  · have u := orbit_degree four hr small
    have lr := (Nat.le_log_of_pow_le (by decide : 1 < 2) small).trans_lt
      (Nat.log_lt_self 2 (show H.index ≠ 0 by omega))
    have l := act sm (lr.trans_le lt) (conjugation E)
    exact (Subgroup.derivedSeries_antitone G u).trans
      ((commutator_mono l l).trans (regular_comm all))
  have one : r = 1 := by
    by_contra bad
    exact four ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r)).trans small)
  rw [one,pow_one] at sz
  rw [one,show matrixOrder p 1 = p-1 by simp [matrixOrder]] at aut
  have two := hp.two_le
  have c : Nat.card (conjugation E).range ≤ Nat.card (MulAut E) :=
    Nat.card_le_card_of_injective _ (conjugation E).range.subtype_injective
  have u := c.trans (Nat.le_of_dvd (by omega : 0 < p-1) aut)
  have l := finite_image (conjugation E) (by omega : Nat.card (conjugation E).range ≤ 2^2)
  have t : 3 ≤ deg H.index := (show 3 ≤ deg 2 by decide).trans (deg_mono (by omega))
  exact (Subgroup.derivedSeries_antitone G t).trans
    ((commutator_mono l l).trans (regular_comm all))

theorem maximal_case (max : IsCoatom H) :
    ∀ {n}, Earlier n → H.index ≤ n → Subgroup.derivedSeries G (deg H.index) ≤ H := by
  obtain ⟨F,group,q,K,sur,e,size,co,core⟩ := primitive_quotient max
  let : Finite F := Finite.of_surjective q sur
  let : Group.IsSolvable F := Group.isSolvable_of_surjective sur
  intro n sm le
  rw [size,e]
  intro x hx
  exact primitive_case co core sm (size.ge.trans le)
    (Subgroup.map_derivedSeries_le_derivedSeries q _ (mem_map_of_mem q hx))

/-- Cost the whole permutation action by summing the charges of
its primitive sections. An intermediate index is strictly smaller. -/
theorem Earlier.stabilizer (sm : Earlier n) (H : Subgroup G) (size : H.index ≤ n) :
    Subgroup.derivedSeries G (deg H.index) ≤ H := by
  by_cases top : H = ⊤
  · rw [top]; exact le_top
  obtain ⟨J,sub,max⟩ := next_overgroup top
  let b := J.index
  let t := (H.subgroupOf J).index
  have bp : 0 < b := Nat.pos_of_ne_zero J.index_ne_zero_of_finite
  have eq : b*t = H.index := (mul_comm _ _).trans (relIndex_mul_index sub.le)
  have tp : 1 < t := one_lt_index_of_ne_top max.1
  have lb : J.index < H.index := (lt_mul_of_one_lt_right bp tp).trans_eq eq
  have lt : t ≤ n := ((Nat.le_mul_of_pos_left _ bp).trans_eq eq).trans size
  have h := maximal_case max sm lt
  have guard := sm.stabilizer J (lb.le.trans size)
  have a := restrict_derived guard (deg t)
  exact (Subgroup.derivedSeries_antitone G (deg_pair bp (by omega : 0 < t) eq.le)).trans
    (a.trans ((map_mono h).trans (map_subgroupOf_eq_of_le sub.le).le))
termination_by H.index

end BGT.Gap.Power.Length
