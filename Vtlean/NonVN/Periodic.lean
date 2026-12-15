import Vtlean.NonVN.Schreier
import Vtlean.NonVN.Congruence

/-!
# A periodic orbit via one congruence collision

Choose the smallest integral constant controlling the entire forward
orbit. Dividing a nonzero congruence difference by thirteen would
produce a strictly smaller constant.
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

variable {Q : Type v} [CommGroup Q]

theorem Gauge.injective (b : Gauge Q) : Function.Injective (powMonoidHom 13 : Q →* Q) := by
  intro x y h
  have he : (x⁻¹*y)^13 = 1 := by
    change powMonoidHom 13 _ = _
    rw [map_mul,map_inv,h,inv_mul_cancel]
  by_contra hxy
  have hu := b.scale (x⁻¹*y)
  rw [he,b.unit] at hu
  linarith [b.lower _ (mt inv_mul_eq_one.mp hxy)]

def Sized (b : Gauge Q) (σ : MulAut Q) (M D : ℕ) (x : Q) :=
  ∀ n : ℕ, b.size ((σ^n) x) ≤ (D:ℝ)*3^(n/M)

theorem Sized.shift {b : Gauge Q} {σ : MulAut Q} {x : Q} (h : Sized b σ M D x)
    (hm : 0 < M) (n : ℕ) {i : ℕ} (hi : i ≤ M) :
    b.size ((σ^n) ((σ^i) x)) ≤ (D:ℝ)*3^(n/M+1) := by
  rw [←MulAut.mul_apply,←pow_add]
  apply (h _).trans
  have he := Nat.div_le_div_right (c:=M) (Nat.add_le_add_left hi n)
  rw [Nat.add_div_right _ hm] at he
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)

theorem Gauge.period [Nontrivial Q] (b : Gauge Q) (σ : MulAut Q)
    (hc : CyclicSeries N r) (f : N →* Q) (hs : Function.Surjective f)
    (ho : ∀ q, ∃ D, Sized b σ (13^r) D q) :
    ∃ x : Q, x ≠ 1 ∧ ∃ m : ℕ, 0 < m ∧ (σ^m) x = x := by
  classical
  let M := (13:ℕ)^r
  have hm : 0 < M := by unfold M; positivity
  let P := fun d : ℕ => ∃ x : Q, x ≠ 1 ∧ Sized b σ M d x
  have hp : ∃ d, P d := by
    obtain ⟨x,hx⟩ := exists_ne (1:Q)
    obtain ⟨d,hd⟩ := ho x
    exact ⟨d,x,hx,hd⟩
  let D := Nat.find hp
  obtain ⟨x,hx,hbd⟩ : P D := Nat.find_spec hp
  obtain ⟨i,j,hij,hj,y,hy⟩ := collision b.injective hc f hs (fun n => (σ^n) x)
  have he : y = 1 := by
    by_contra hny
    have hl (n : ℕ) : 13*b.size ((σ^n) y) ≤ 6*(D:ℝ)*3^(n/M) := by
      rw [←b.scale,←map_pow,←hy,map_mul,map_inv]
      apply (b.mul _ _).trans
      rw [b.inv]
      have hi' := hbd.shift hm n (hij.le.trans hj)
      have hj' := hbd.shift hm n hj
      rw [pow_succ] at hi' hj'
      linarith only [hi',hj']
    have h0 := hl 0
    simp only [pow_zero,MulAut.one_apply,Nat.zero_div,mul_one] at h0
    have hD : 2 ≤ D := by
      by_contra! h
      have hu : (D:ℝ) ≤ 1 := by exact_mod_cast (show D ≤ 1 by omega)
      linarith [b.lower y hny]
    apply Nat.find_min hp (show D-1 < D by omega)
    refine ⟨y,hny,?_⟩
    intro n
    rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]
    have hD' : 2 ≤ (D:ℝ) := by exact_mod_cast hD
    linarith only [hl n,mul_le_mul_of_nonneg_right hD' (by positivity : (0:ℝ) ≤ 3^(n/M)),
      show 0 ≤ (3:ℝ)^(n/M) by positivity]
  rw [he,one_pow,inv_mul_eq_one] at hy
  refine ⟨x,hx,j-i,by omega,(σ^i).injective ?_⟩
  rw [←MulAut.mul_apply,←pow_add,Nat.add_sub_of_le hij.le]
  exact hy.symm

end Extension

end Vtlean.NonVN
