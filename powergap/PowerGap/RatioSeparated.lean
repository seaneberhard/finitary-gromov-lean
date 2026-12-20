/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioFrame

/-! If every sufficiently short near-rotation is trivial, the compressed products realize a packing instance of the required size. The ambient marking can be arbitrarily large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable (V : Frame W L d C δ)

def Detect (z : ℕ) : Prop := ∀ x ∈ P.dom^z, V.Z.Near x (1/100) → x = 1

theorem apart (sep : V.Detect z) (le : n ≤ L) (room : n+n ≤ z)
    (hx : x ∈ P.dom^n) (hy : y ∈ P.dom^n) (ne : x ≠ y) :
    1/1000 < ‖V.Z.compress x - V.Z.compress y‖ := by
  by_contra! close
  have a := compress_precision V.big le
  have near := V.Z.compress_near (by have := V.room; omega : n ≤ N) hx hy
    (a.1.trans a.2) close
  exact ne (inv_mul_eq_one.mp (sep _ (mem_power_le W.unit (inv_power W.inv hx) hy room) near))

theorem realize (sep : V.Detect z) (sub : S ⊆ P.dom) (big : 64 ≤ J)
    (jl : J ≤ L) (len : n*J ≤ L) (room : n*J+n*J ≤ z) (dim : 4*d ≤ m) :
    Realized (S^n).card J m := by
  classical
  have le := Nat.le_mul_of_pos_right n (by omega : 0 < J)
  have a := compress_precision V.big len
  have t : ((L:ℝ)^1599)⁻¹ ≤ ((J:ℝ)^1599)⁻¹ := by
    have jp : 0 < (J:ℝ) := by exact_mod_cast (by omega : 0 < J)
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ jp.le (Nat.cast_le.mpr jl) 1599)
  have acc := a.1.trans t
  have lim : n*J ≤ N := by have := V.room; omega
  have low := le.trans lim
  have small := (compress_precision V.big (le.trans len)).1.trans t
  let X := (P.dom^n).image V.Z.compress
  let Y := (P.dom^(n*J)).image V.Z.compress
  refine ⟨V.Z.space,inferInstance,inferInstance,inferInstance,inferInstance,X,Y,big,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : X.card = (P.dom^n).card := by
      apply card_image_of_injOn
      intro x hx y hy e
      by_contra ne
      have b := V.apart sep (le.trans len) (by omega) hx hy ne
      rw [e,sub_self] at b
      apply b.not_ge
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      change ‖(0 : V.Z.space)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg v)
    rw [eq]
    exact card_le_card (pow_subset_pow_left sub)
  · rw [V.Z.dim_space]
    exact (Nat.mul_le_mul_left 4 V.rank).trans dim
  · exact mem_image.mpr ⟨1,one_mem_pow W.unit,compress_one V.Z⟩
  · exact image_mono _ (pow_subset_pow_right W.unit le)
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact V.Z.compress_norm u
  · intro x hx v
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left small 1) (norm_nonneg v)).trans
      (compress_lower V.Z low hu v)
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact V.apart sep len room hu hv (fun e => ne (congrArg _ e))
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have hy := inv_power W.inv hu
    refine ⟨_,mem_image_of_mem _ hy,?_⟩
    have e := compress_pair V.Z (pow_subset_pow_right W.unit low hu) low hy
    rw [mul_inv_cancel,compress_one] at e
    exact e.trans small
  intro x hx
  obtain ⟨u,hu,b⟩ := compress_products V.Z low lim hx
  exact ⟨_,mem_image_of_mem _ hu,b.trans (by rw [← Nat.cast_mul]; exact acc)⟩

end Frame

end BGT.Gap.Power.Ratio
