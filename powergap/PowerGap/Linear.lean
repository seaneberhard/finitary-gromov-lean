/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- Adapted from Anish Gupta’s GrowthGap.Solvable{Weight,Abelian,Irred,Linear}
(revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5, Apache-2.0).
The dimensional induction and its numerical budgets have been modified. -/
module
public import PowerGap.Perm

/-! A derived-length bound over any field. The elementary abelian section
in the projective case has order divisible by the index of the
maximal abelian subgroup in its preimage. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Subgroup Module Classical

section Weight
variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {W : Submodule K V} {n i : ℕ}

theorem kill_weight [IsAlgClosed K] [Finite G] [Group.IsSolvable G] [FiniteDimensional K V]
    (u : SimpleSpace ρ) (sm : Earlier (finrank K V))
    {H : Subgroup G} (t : Stable (ρ.comp H.subtype) W)
    (ne : W ≠ ⊥) (lt : finrank K W < finrank K V)
    (le : Subgroup.derivedSeries G i ≤ H) (bd : i+deg (finrank K W) ≤ deg (finrank K V)) :
    Subgroup.derivedSeries G (fee (finrank K V)-2) ≤ ρ.ker := by
  have pos := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr ne)
  obtain ⟨Y,s,nz,simple⟩ := simple_subspace t.onSpace pos
  let U := Y.map W.subtype
  have une : U ≠ ⊥ := by
    have eq := (Submodule.equivMapOfInjective W.subtype W.injective_subtype Y).finrank_eq
    rwa [Ne,← Submodule.finrank_eq_zero,← eq,Submodule.finrank_eq_zero]
  have earlier := sm.simple s.onSpace (Y.finrank_le.trans_lt lt) simple
  have b := deg_mono Y.finrank_le
  apply (Subgroup.derivedSeries_antitone G
    (by unfold fee; omega : i+(fee (finrank K Y)-2) ≤ fee (finrank K V)-2)).trans
  apply u.normal_fix _ une
  intro g hg x hx
  obtain ⟨y,hy,rfl⟩ := restrict_derived le _ hg
  obtain ⟨v,hv,rfl⟩ := hx
  exact congrArg Subtype.val (s.fix (earlier hy) hv)

end Weight

section Abelian
variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {E : Subgroup G}

theorem nonscalar [Finite G] [Group.IsSolvable G] [FiniteDimensional K V]
    [Nontrivial V] [IsAlgClosed K] [E.Normal] [IsMulCommutative E]
    (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (sm : Earlier (finrank K V)) (out : ¬ E ≤ center G) :
    Subgroup.derivedSeries G (fee (finrank K V) - 2) ≤ ρ.ker := by
  obtain ⟨χ,ne⟩ := weight_exists (ρ.comp E.subtype)
  have size := orbit_size ρ χ
  have proper := u.proper faith out ne
  have pos := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr ne)
  have lt := (lt_mul_of_one_lt_left pos (one_lt_index_of_ne_top proper)).trans_le size
  have le := sm.stabilizer (inertia E χ) ((Nat.le_mul_of_pos_right _ pos).trans size)
  have bd := deg_pair (Nat.pos_of_ne_zero (inertia E χ).index_ne_zero_of_finite) pos size
  exact kill_weight u sm (inertia_stable ρ χ) ne lt le bd

end Abelian

section Irreducible
variable {G F K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [Finite G] [Group.IsSolvable G] [FiniteDimensional K V] [IsAlgClosed K]
  {ρ : Representation K G V}

theorem projective [Nontrivial V] [Group F] [Finite F]
    (u : SimpleSpace ρ) (faith : Function.Injective ρ) (sm : Earlier (finrank K V))
    (c : CentralAbelian G) (q : G →* F) (eq : q.ker = center G)
    (sur : Function.Surjective q) (E : Subgroup F) [E.Normal]
    [Nontrivial E] [IsMulCommutative E] {p : ℕ} (hp : p.Prime) (ex : ∀ x : E, x^p = 1) :
    Subgroup.derivedSeries G (fee (finrank K V) - 2) ≤ ρ.ker := by
  let N := E.comap q
  let τ := ρ.comp N.subtype
  have two : ClassTwo N := projective_class eq E
  obtain ⟨z⟩ := u.centerActs (N := N) faith c
  obtain ⟨A,ab,max⟩ := maximal_abelian N
  have inc : center N ≤ A := (center_le_centralizer _).trans max
  let : A.Normal := two.normal inc
  obtain ⟨χ,ne⟩ := weight_exists (τ.comp A.subtype)
  let W := BGT.LinearLength.weight (τ.comp A.subtype) χ
  have pos : 0 < finrank K W := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr ne)
  have size : A.index * finrank K W ≤ finrank K V := by
    have le := z.inertia_le two max ne
    have idx := Nat.le_of_dvd (Nat.pos_of_ne_zero (inertia A χ).index_ne_zero_of_finite)
      (index_dvd_of_le le)
    exact (Nat.mul_le_mul_right _ idx).trans (orbit_size τ χ)
  have sq : Nat.card E ≤ A.index^2 := by
    rw [← projective_center c eq sur]
    exact two.bound inc z.z z.inj
  have big : 1 < Nat.card E := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have h : 2 ≤ A.index := by
    by_contra! h
    have b := sq.trans (Nat.pow_le_pow_left (show A.index ≤ 1 by omega) 2)
    omega
  have lt := (lt_mul_of_one_lt_left pos h).trans_le size
  obtain ⟨r,rp,sz,auto,act⟩ := elementary_step hp ex big
  let f := (conjugation E).comp q
  have step : ∃ i, Subgroup.derivedSeries G i ≤ f.ker ∧
      i+1+deg (finrank K W) ≤ deg (finrank K V) := by
    have dvd : A.index ∣ Nat.card E := by
      rw [← projective_center c eq sur]
      exact index_dvd_of_le inc
    rw [sz] at sq dvd
    have sum := deg_pair (show 0 < A.index by omega) pos size
    rcases projective_degree hp rp h sq dvd with ⟨lt',charge⟩|small
    · have a := (Nat.le_mul_of_pos_right A.index pos).trans size
      exact ⟨fee r,act sm (lt'.trans_le a) f,by omega⟩
    have lower : 3 ≤ deg A.index := (show 3 ≤ deg 2 by decide).trans (deg_mono h)
    have div := f.range.card_subgroup_dvd_card.trans auto
    exact ⟨deg A.index - 1, image_weight f ((weight_mono div small.1.ne').trans small.2),by omega⟩
  obtain ⟨i,le,bd⟩ := step
  have next : Subgroup.derivedSeries G (i+1) ≤ centralizer (N : Set G) :=
    (commutator_mono le le).trans (projective_comm eq E)
  exact kill_weight u sm (centralizer_stable ρ χ) ne lt next bd

theorem simple_case (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (sm : Earlier (finrank K V)) :
    Subgroup.derivedSeries G (fee (finrank K V) - 2) ≤ ρ.ker := by
  cases subsingleton_or_nontrivial V with
  | inl t => exact fun _ _ => ker_iff.mpr (fun _ => Subsingleton.elim _ _)
  | inr t =>
    by_cases c : CentralAbelian G
    case neg =>
      unfold CentralAbelian at c
      push Not at c
      obtain ⟨E,_,_,out⟩ := c
      exact nonscalar u faith sm out
    by_cases centerAll : center G = ⊤
    · apply (Subgroup.derivedSeries_antitone G
        (by unfold fee; omega : 0+1 ≤ fee (finrank K V)-2)).trans
      apply commutator_le.mpr
      intro x _ y _
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp
        (show y ∈ center G by rw [centerAll]; trivial) x)]
      exact ρ.ker.one_mem
    let : Nontrivial (G ⧸ center G) := QuotientGroup.nontrivial_iff.mpr centerAll
    obtain ⟨p,E,hp,_,_,_,ex⟩ := elementary_normal (G ⧸ center G)
    exact projective u faith sm c (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _)
      (QuotientGroup.mk'_surjective _) E hp ex

end Irreducible

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] [Group.IsSolvable G]

theorem core_bound [Finite G] [IsAlgClosed K] {n : ℕ} (sm : Earlier n) : CoreBound G K n := by
  intro U _ _ _ τ le u
  let : Finite τ.asGroupHom.range := Finite.of_surjective _ τ.asGroupHom.rangeRestrict_surjective
  let : Group.IsSolvable τ.asGroupHom.range := Group.isSolvable_of_surjective τ.asGroupHom.rangeRestrict_surjective
  apply pull_image τ
  apply simple_case _ (image_faithful τ) (sm.mono le)
  exact fun W s => u W fun g => s (τ.asGroupHom.rangeRestrict g)

theorem step_dimension [Finite G] (ρ : Representation K G V)
    (sm : Earlier (finrank K V)) : Subgroup.derivedSeries G (fee (finrank K V)) ≤ ρ.ker := by
  let L := AlgebraicClosure K
  let W := Fin (finrank K V) → L
  obtain ⟨f,inj⟩ := extend K V L
  let τ : Representation L G W := f.comp ρ
  have eq : finrank L W = finrank K V := by rw [finrank_pi,Fintype.card_fin]
  have s : Earlier (finrank L W) := eq.symm ▸ sm
  have h := by_flag τ s (core_bound s)
  rw [eq] at h
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply inj
  exact (MonoidHom.mem_ker.mp (h hx)).trans f.map_one.symm

theorem earlier (n : ℕ) : Earlier n := by
  induction n with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    constructor
    · intro K G V _ _ _ _ _ _ _ ρ lt
      exact step_dimension ρ (ih.mono (Nat.le_of_lt_succ lt))
    intro K G V _ _ _ _ _ _ _ _ ρ lt s
    exact core_bound ih ρ (Nat.le_of_lt_succ lt) s

theorem action_fee {ρ : Representation K G V} [Finite ρ.asGroupHom.range] :
    Subgroup.derivedSeries G (fee (finrank K V)) ≤ ρ.ker := by
  let : Group.IsSolvable ρ.asGroupHom.range := Group.isSolvable_of_surjective ρ.asGroupHom.rangeRestrict_surjective
  exact pull_image ρ (step_dimension _ (earlier _))

end BGT.Gap.Power.Length
