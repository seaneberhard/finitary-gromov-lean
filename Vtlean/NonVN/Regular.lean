import Vtlean.NonVN.Diffusion
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The real right regular representation and disjoint left translates
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G}

abbrev SquareSummable (G : Type u) := lp (fun _ : G => ℝ) 2

namespace Regular
section Reindex
omit [Group G]

theorem norm_sum (f : SquareSummable G) (B : Finset G) (h : ∀ x ∉ B, f x = 0) :
    ‖f‖^2 = ∑ x ∈ B, f x ^ 2 := by
  rw [←real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp only [Real.inner_apply,←sq]
  exact tsum_eq_sum fun x hx => by simp [h x hx]

theorem mem (f : G → ℝ) (B : Finset G) (h : ∀ x ∉ B, f x = 0) : Memℓp f 2 :=
  (memℓp_zero (by
    apply B.finite_toSet.subset
    exact fun x hx => by_contra fun hh => hx (h x hh))).of_exponent_ge (by norm_num)

def reindexVector (σ : Equiv.Perm G) (f : SquareSummable G) : SquareSummable G := by
  refine ⟨f ∘ σ,?_⟩
  change Memℓp (E:=fun _ : G => ℝ) (fun i => f (σ i)) 2
  apply memℓp_gen
  have h := Memℓp.summable (by norm_num) (lp.memℓp f)
  exact σ.summable_iff.mpr h

def reindex (σ : Equiv.Perm G) : SquareSummable G →ₗᵢ[ℝ] SquareSummable G where
  toFun := reindexVector σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
      lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact σ.tsum_eq (fun x => ⟪f x,f x⟫)

theorem index_apply (σ : Equiv.Perm G) (f : SquareSummable G) (x : G) :
    reindex σ f x = f (σ x) := rfl



end Reindex

def action (G : Type u) [Group G] : Rotation G (SquareSummable G) where
  act := {
    toFun := fun g => (reindex (Equiv.mulRight g)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext x
      change f (x*1) = f x
      rw [mul_one]
    map_mul' := by
      intro g k
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext x
      change f (x*(g*k)) = f (x*g*k)
      rw [mul_assoc] }
  contr g := (reindex (Equiv.mulRight g)).norm_toContinuousLinearMap_le

theorem apply_act (x g : G) (f : SquareSummable G) :
    (action G).act g f x = f (x*g) := rfl

def translate (y : G) := reindex (Equiv.mulLeft y⁻¹)

theorem apply_translate (x y : G) (f : SquareSummable G) : translate y f x = f (y⁻¹*x) := rfl

theorem delta_translate (y t : G) (f : SquareSummable G) :
    (action G).delta (translate y f) t = translate y ((action G).delta f t) := by
  apply lp.ext
  funext x
  change f (y⁻¹*(x*t))-f (y⁻¹*x) = f (y⁻¹*x*t)-f (y⁻¹*x)
  rw [mul_assoc]

theorem fixed (h : Marking S) (z : SquareSummable G) (hz : (action G).D S z = 0) :
    ∀ g, (action G).act g z = z := by
  have he (g : G) (hg : g ∈ S) : (action G).act g z = z := by
    have hp := le_card_avg (f:=fun s => ‖(action G).delta z s‖^2)
      h (fun t _ => sq_nonneg _) hg
    rw [Rotation.energy_identity _ h,←Rotation.D_apply,hz,inner_zero_right,mul_zero,mul_zero] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((action G).delta z g)] :
      ‖(action G).delta z g‖ = 0))
  intro g
  have hg : g ∈ Subgroup.closure (S:Set G) := by rw [h.gen]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact he x hx
  | one => simp
  | mul x y _ _ ih ih' => rw [map_mul,mul_apply_eq_comp,ih',ih]
  | inv x _ ih =>
    calc
      _ = (action G).act x⁻¹ ((action G).act x z) := by rw [ih]
      _ = z := Rotation.cancel _ _ _

theorem orthogonal (h : Marking S) (f z : SquareSummable G) (y : G)
    (hz : (action G).D S z = 0) : ⟪z,f-translate y f⟫ = 0 := by
  have he (x : G) : z x = z 1 := by
    have hh := congrArg (fun w : SquareSummable G => w 1) (fixed h z hz x)
    change z (1*x) = z 1 at hh
    rwa [one_mul] at hh
  have hu : translate y z = z := by
    apply lp.ext
    funext x
    rw [apply_translate,he (y⁻¹*x),he x]
  rw [inner_sub_right,←show ⟪translate y z,translate y f⟫ = ⟪z,f⟫ from
    (translate y).inner_map_map z f,hu,sub_self]

end Regular

end Vtlean.NonVN
