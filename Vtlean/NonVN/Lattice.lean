import Vtlean.NonVN.Periodic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Periodic elements in all nontrivial finitely generated abelian quotients

The finite torsion component gives a periodic element directly, or the
free integral coordinates separate points and supply a lattice size.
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

variable {Q : Type v} [CommGroup Q] {ι : Type} [Fintype ι]
open Multiplicative

def lattice_size (x : ι → Multiplicative ℤ) : ℝ :=
  ∑ i, |((toAdd (x i):ℤ):ℝ)|

theorem lattice_lower {x : ι → Multiplicative ℤ} (hx : x ≠ 1) :
    1 ≤ lattice_size x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hh : toAdd (x i) ≠ 0 := fun he => hi (toAdd.injective he)
  apply le_trans _ (Finset.single_le_sum (f:=fun j => |((toAdd (x j):ℤ):ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact_mod_cast Int.one_le_abs hh

theorem lattice_gauge (f : Q →* (ι → Multiplicative ℤ))
    (hf : ∀ x, f x = 1 → x = 1) : Nonempty (Gauge Q) := by
  refine ⟨fun x => lattice_size (f x),by simp [lattice_size],
    fun x hx => lattice_lower (mt (hf x) hx),?_,?_,?_⟩
  · intro x y
    simp only [lattice_size,map_mul,Pi.mul_apply,toAdd_mul,Int.cast_add,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
  · intro x
    simp [lattice_size]
  · intro x
    rw [map_pow,lattice_size,lattice_size,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.pow_apply,toAdd_pow,nsmul_eq_mul,Int.cast_mul,abs_mul]
    norm_num

def HasPeriod (σ : MulAut Q) : Prop := ∃ x : Q, x ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ (σ^n) x = x

theorem repeated {σ : MulAut Q} {x : Q} (hx : x ≠ 1) {i j : ℕ}
    (hij : i < j) (he : (σ^i) x = (σ^j) x) : HasPeriod σ := by
  refine ⟨x,hx,j-i,by omega,(σ^i).injective ?_⟩
  rw [←MulAut.mul_apply,←pow_add,Nat.add_sub_of_le hij.le]
  exact he.symm

theorem gauge_or_period [Group.FG Q] (σ : MulAut Q) (h : ¬ HasPeriod σ) :
    Nonempty (Gauge Q) := by
  obtain ⟨α,ι,_,_,p,hp,e,⟨g⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod Q
  let F := (i : α) → Multiplicative (ZMod (p i ^ e i))
  have hi (i : α) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite F := by unfold F; infer_instance
  let a := (MonoidHom.fst _ _).comp g.toMonoidHom
  let b := (MonoidHom.snd _ _).comp g.toMonoidHom
  have ext (x y : Q) (ha : a x = a y) (hb : b x = b y) : x = y :=
    g.injective (Prod.ext ha hb)
  apply lattice_gauge a
  intro x hx
  by_contra hn
  obtain ⟨n,hn',he⟩ := (isOfFinOrder_of_finite (b x)).exists_pow_eq_one
  have hu : x ^ n = 1 := ext _ _ (by rw [map_pow,hx,one_pow,map_one])
    (by rw [map_pow,he,map_one])
  have hc (i : ℕ) : a ((σ^i) x) = 1 := by
    apply pow_left_injective hn'.ne'
    dsimp only
    rw [←map_pow,←map_pow,hu,map_one,map_one,one_pow]
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => b ((σ^i) x))
  have ht := ext _ _ ((hc i).trans (hc j).symm) heq
  exact h ((lt_or_gt_of_ne hij).elim (fun hi => repeated hn hi ht)
    (fun hi => repeated hn hi ht.symm))

theorem periodic_quotient [Group.FG Q] [Nontrivial Q] (h : Slow J t (13^r) S)
    (hle : N ≤ J) (hfin : N.relIndex J ≠ 0) (hc : CyclicSeries N r)
    (ht : t ∈ normalizer (N:Set G)) (f : N →* Q) (hs : Function.Surjective f)
    (σ : MulAut Q) (he : ∀ x, σ (f x) = f (restrictAction ht x)) :
    HasPeriod σ := by
  by_contra hn
  obtain ⟨b⟩ := gauge_or_period σ hn
  exact hn (b.period σ hc f hs (h.quotient_orbit hle hfin ht f hs σ he b))

end Extension

end Vtlean.NonVN
