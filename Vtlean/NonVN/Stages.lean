import Vtlean.NonVN.Hall
import Vtlean.NonVN.Inherited

/-!
# Central layers with different periods for conjugation
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Extension

open Subgroup
variable {J K N : Subgroup G} {t : G} {S U : Finset G}
variable {r M D : ℕ} {X d R : ℝ}

open scoped commutatorElement
variable {A B : Subgroup G}

/-- The elements normalizing A and commuting with every element of X modulo A. -/
def modCenter (A : Subgroup G) (X : Set G) : Subgroup G where
  carrier := {g | g ∈ normalizer (A:Set G) ∧ ∀ x ∈ X, ⁅g,x⁆ ∈ A}
  one_mem' := ⟨(normalizer (A:Set G)).one_mem,fun x _ => by simp [commutatorElement_def]⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨(normalizer (A:Set G)).mul_mem hg.1 hk.1,?_⟩
    intro x hx
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact A.mul_mem ((mem_normalizer_iff.mp hg.1 _).mp (hk.2 x hx)) (hg.2 x hx)
  inv_mem' := by
    intro g hg
    have hi := (normalizer (A:Set G)).inv_mem hg.1
    refine ⟨hi,?_⟩
    intro x hx
    rw [commutatorElement_inv_left,←commutatorElement_inv]
    simpa only [inv_inv] using (mem_normalizer_iff.mp hi _).mp (A.inv_mem (hg.2 x hx))

theorem mem_modCenter {X : Set G} : t ∈ modCenter A X ↔
    t ∈ normalizer (A:Set G) ∧ ∀ x ∈ X, ⁅t,x⁆ ∈ A := Iff.rfl

theorem normalizes_derived (ht : t ∈ normalizer (N:Set G)) :
    t ∈ normalizer (↑(⁅N,N⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq,map_commutator,mem_normalizer_iff_map_conj_eq.mp ht]

theorem normalizes_layer (ha : ⁅N,N⁆ ≤ A) (ha' : A ≤ N) :
    N ≤ normalizer (A:Set G) :=
  le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_rfl ha').trans ha)

/-- A chain over the commutator subgroup. A different positive period
is allowed at each step, and the product works simultaneously. -/
inductive Stages (N : Subgroup G) (t : G) : Subgroup G → Prop
  | base : Stages N t ⁅N,N⁆
  | next {A B : Subgroup G} {m : ℕ} :
      Stages N t A → A ≤ B → B ≤ N → t ∈ normalizer (B:Set G) →
      0 < m → (∀ x ∈ B, ⁅t^m,x⁆ ∈ A) → Stages N t B

namespace Stages

theorem above (h : Stages N t A) : ⁅N,N⁆ ≤ A := by
  induction h with
  | base => exact le_rfl
  | next _ hab _ _ _ _ ih => exact ih.trans hab

theorem inside_kernel (h : Stages N t A) : A ≤ N := by
  cases h with
  | base => exact (commutator_le_sup N N).trans (sup_le le_rfl le_rfl)
  | next _ _ hb _ _ _ => exact hb

theorem invariant (h : Stages N t A) (ht : t ∈ normalizer (N:Set G)) :
    t ∈ normalizer (A:Set G) := by
  cases h with
  | base => exact normalizes_derived ht
  | next _ _ _ ht' _ _ => exact ht'

theorem periods (h : Stages N t A) (ht : t ∈ normalizer (N:Set G)) :
    ∃ p : ℕ, 0 < p ∧ ∀ m : ℕ, p ∣ m →
      ∃ n, iterate (N ⊔ zpowers (t^m)) A n ≤ ⁅N,N⁆ := by
  induction h with
  | base => exact ⟨1,by decide,fun _ _ => ⟨0,le_rfl⟩⟩
  | @next A B m hA hab hb _ hm step ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨p*m,Nat.mul_pos hp hm,?_⟩
    intro q hq
    obtain ⟨n,hn⟩ := he q (dvd_trans (dvd_mul_right p m) hq)
    have ht' : t^m ∈ modCenter A (B:Set G) :=
      ⟨(normalizer (A:Set G)).pow_mem (hA.invariant ht) _,step⟩
    have htq : t^q ∈ modCenter A (B:Set G) := by
      obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_left m p) hq
      rw [ha,pow_mul]
      exact (modCenter A (B:Set G)).pow_mem ht' _
    have hu : N ⊔ zpowers (t^q) ≤ modCenter A (B:Set G) := by
      refine sup_le ?_ (zpowers_le.mpr htq)
      intro x hx
      exact ⟨normalizes_layer hA.above hA.inside_kernel hx,
        fun y hy => hA.above (commutator_mem_commutator hx (hb hy))⟩
    have hh : ⁅B,N ⊔ zpowers (t^q)⁆ ≤ A := by
      rw [commutator_comm,commutator_le]
      exact fun x hx => (mem_modCenter.mp (hu hx)).2
    refine ⟨n+1,?_⟩
    rw [iterate_succ]
    exact (iterate_mono _ hh _).trans hn

end Stages

theorem Stages.enlarge (h : Stages N t A) (ht : t ∈ normalizer (N:Set G))
    {x : G} (hx : x ∈ N) (hx' : x ∉ A) {m : ℕ} (hm : 0 < m) (hh : ⁅t^m,x⁆ ∈ A) :
    ∃ B, A < B ∧ Stages N t B := by
  let B := N ⊓ modCenter A {t^m}
  have hb (y : G) : y ∈ B ↔ y ∈ N ∧ ⁅t^m,y⁆ ∈ A := by
    constructor
    · intro hy
      exact ⟨hy.1,by rw [←commutatorElement_inv]; exact A.inv_mem (hy.2.2 _ rfl)⟩
    · rintro ⟨hy,hc⟩
      refine ⟨hy,normalizes_layer h.above h.inside_kernel hy,?_⟩
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz,←commutatorElement_inv]
      exact A.inv_mem hc
  have ha := h.invariant ht
  have hab : A ≤ B := by
    intro y hy
    have htm := (normalizer (A:Set G)).pow_mem ha m
    exact (hb y).mpr ⟨h.inside_kernel hy,A.mul_mem
      ((mem_normalizer_iff.mp htm _).mp hy) (A.inv_mem hy)⟩
  have he (y : G) : ⁅t^m,t*y*t⁻¹⁆ = t*⁅t^m,y⁆*t⁻¹ := by
    have hid : MulAut.conj t t = t := by simp
    change ⁅t^m,MulAut.conj t y⁆ = MulAut.conj t ⁅t^m,y⁆
    rw [map_commutatorElement,map_pow,hid]
  have hn : t ∈ normalizer (B:Set G) := by
    apply mem_normalizer_iff.mpr
    intro y
    rw [hb,hb,he,←mem_normalizer_iff.mp ht,←mem_normalizer_iff.mp ha]
  exact ⟨B,lt_of_le_not_ge hab (fun hu => hx' (hu ((hb x).mpr ⟨hx,hh⟩))),
    .next h hab inf_le_left hn hm (fun y hy => ((hb y).mp hy).2)⟩

end Extension

end Vtlean.NonVN
