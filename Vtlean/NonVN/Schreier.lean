import Vtlean.NonVN.Slow
import Vtlean.NonVN.PowerCore

/-!
# Transferring slow conjugation to a finite-index subgroup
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

open scoped Classical

/-- A subadditive length on a finite-index subgroup is bounded by the
ambient word length, with a constant depending on the subgroup. -/
theorem length_bound (hN : N.relIndex J ≠ 0) (hS : closure (S:Set G) = J)
    (L : G → ℝ) (h1 : L 1 = 0)
    (hm : ∀ x ∈ N, ∀ y ∈ N, L (x*y) ≤ L x + L y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ x ∈ ball S R, x ∈ N → L x ≤ (R+1)*C := by
  obtain ⟨F,hF⟩ := representatives hN
  let U := insert 1 F
  let B := U ∪ (U⁻¹*(S∪S⁻¹)*U)
  obtain ⟨b,hb⟩ := (B.finite_toSet.image L).bddAbove
  have hbound (x) (hx : x ∈ B) : L x ≤ b := hb ⟨x,hx,rfl⟩
  have hb' : 0 ≤ b := h1 ▸ hbound 1 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hword (w : List G) (hw : ∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) :
      ∃ u ∈ U, u ∈ J ∧ ∃ z ∈ N, w.prod = u*z ∧ L z ≤ w.length*b := by
    induction w with
    | nil =>
      exact ⟨1,Finset.mem_insert_self _ _,J.one_mem,1,N.one_mem,by simp,by simp [h1]⟩
    | cons s w ih =>
      rw [List.forall_mem_cons] at hw
      obtain ⟨u,hu,huj,z,hz,he,hl⟩ := ih hw.2
      have hs : s ∈ S ∪ S⁻¹ := by simpa using hw.1
      have hs' : s ∈ J := by
        rw [←hS]
        exact hw.1.elim (fun h => subset_closure h)
          (fun h => inv_mem_iff.mp (subset_closure h))
      obtain ⟨v,hv,hvj,hd⟩ := hF (s*u) (J.mul_mem hs' huj)
      have hv' : v ∈ U := Finset.mem_insert_of_mem hv
      have hi : v⁻¹ ∈ U⁻¹ := Finset.mem_inv.mpr ⟨v,hv',rfl⟩
      have hB : v⁻¹*(s*u) ∈ B := by
        rw [←mul_assoc]
        exact Finset.mem_union_right _ (Finset.mul_mem_mul (Finset.mul_mem_mul hi hs) hu)
      refine ⟨v,hv',hvj,_,N.mul_mem hd hz,?_,?_⟩
      · rw [List.prod_cons,he,←mul_assoc v,mul_inv_cancel_left,mul_assoc]
      · rw [List.length_cons,Nat.cast_succ]
        linarith only [hl,hm _ hd _ hz,hbound _ hB]
  refine ⟨b,hb',?_⟩
  intro R hR x hx hN'
  obtain ⟨w,hw,hl,he⟩ := (mem_ball_iff hR).mp hx
  obtain ⟨u,hu,_,z,hz,he',hb''⟩ := hword w hw
  have heq : x = u*z := he.symm.trans he'
  have hun : u ∈ N := by
    rw [heq] at hN'
    simpa using N.mul_mem hN' (N.inv_mem hz)
  rw [heq]
  linarith only [hm _ hun _ hz,hbound u (Finset.mem_union_left _ hu),hb'',
    mul_le_mul_of_nonneg_right hl hb']

/-- A discrete additive lattice size with exact scaling by thirteen. -/
structure Gauge (Q : Type v) [CommGroup Q] where
  size : Q → ℝ
  unit : size 1 = 0
  lower : ∀ x, x ≠ 1 → 1 ≤ size x
  mul : ∀ x y, size (x*y) ≤ size x + size y
  inv : ∀ x, size x⁻¹ = size x
  scale : ∀ x, size (x^13) = 13*size x

variable {Q : Type v} [CommGroup Q]

def lifted (b : Gauge Q) (f : N →* Q) (x : G) :=
  if h : x ∈ N then b.size (f ⟨x,h⟩) else 0

theorem lifted_eq (b : Gauge Q) (f : N →* Q) (x : N) :
    lifted b f x = b.size (f x) := by
  simp [lifted,x.property]

theorem lifted_mul (b : Gauge Q) (f : N →* Q) (x : G) (hx : x ∈ N) (y : G) (hy : y ∈ N) :
    lifted b f (x*y) ≤ lifted b f x + lifted b f y := by
  let u : N := ⟨x,hx⟩
  let v : N := ⟨y,hy⟩
  change lifted b f (↑(u*v):G) ≤ lifted b f u + lifted b f v
  rw [lifted_eq,lifted_eq,lifted_eq,map_mul]
  exact b.mul _ _

def restrictAction (ht : t ∈ normalizer (N:Set G)) : MulAut N :=
  N.normalizerMonoidHom ⟨t,ht⟩

theorem action_pow (ht : t ∈ normalizer (N:Set G)) (n : ℕ) (x : N) :
    (↑((restrictAction ht ^ n) x):G) = t^n*x*(t^n)⁻¹ := by
  rw [restrictAction,←map_pow]
  rfl

theorem induced_pow (ht : t ∈ normalizer (N:Set G)) (f : N →* Q) (σ : MulAut Q)
    (he : ∀ x, σ (f x) = f (restrictAction ht x)) (n : ℕ) (x : N) :
    (σ^n) (f x) = f ((restrictAction ht^n) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',MulAut.mul_apply,MulAut.mul_apply,ih,he]

theorem Slow.quotient_orbit (h : Slow J t M S) (hle : N ≤ J) (hfin : N.relIndex J ≠ 0)
    (ht : t ∈ normalizer (N:Set G)) (f : N →* Q) (hs : Function.Surjective f)
    (σ : MulAut Q) (he : ∀ x, σ (f x) = f (restrictAction ht x)) (b : Gauge Q) (q : Q) :
    ∃ D : ℕ, ∀ n : ℕ, b.size ((σ^n) q) ≤ (D:ℝ)*3^(n/M) := by
  obtain ⟨x,rfl⟩ := hs q
  have h1 : lifted b f 1 = 0 := by
    change lifted b f (↑(1:N):G) = 0
    rw [lifted_eq,map_one,b.unit]
  obtain ⟨C,hC,hL⟩ := length_bound hfin h.gen _ h1 (lifted_mul b f)
  obtain ⟨R,hR,hw⟩ := h.orbit (hle x.property)
  refine ⟨⌈(R+1)*C⌉₊,?_⟩
  intro n
  let y := (restrictAction ht ^ n) x
  have hy : (y:G) ∈ ball S (3^(n/M)*R) := by rw [action_pow]; exact hw n
  rw [induced_pow ht f σ he,←lifted_eq]
  apply le_trans (hL _ (by positivity) y hy y.property)
  calc
    _ ≤ (3^(n/M)*R+3^(n/M))*C :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (one_le_pow₀ (by norm_num))) hC
    _ = (R+1)*C*3^(n/M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

end Extension

end Vtlean.NonVN
