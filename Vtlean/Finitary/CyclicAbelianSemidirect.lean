import Vtlean.Finitary.CyclicConjugationCharacter
import Mathlib.GroupTheory.SemidirectProduct

/-! # An actual cyclic semidirect product embedded by expanding conjugation -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The actual integer cyclic action on the actual normal subgroup. -/
def cyclicAbelianAction (A : Subgroup G) [A.Normal] (g : G) :
    Multiplicative ℤ →* MulAut A :=
  (MulAut.conjNormal : G →* MulAut A).comp (zpowersHom G g)

/-- The actual semidirect product for that cyclic action. -/
abbrev CyclicAbelianSemidirect (A : Subgroup G) [A.Normal] (g : G) : Type _ :=
  A ⋊[cyclicAbelianAction A g] Multiplicative ℤ

/-- Literal multiplication of the abelian and cyclic factors defines the
actual homomorphism into the original group. -/
def cyclicSemidirectToGroup (A : Subgroup G) [A.Normal] (g : G) :
    CyclicAbelianSemidirect A g →* G :=
  SemidirectProduct.lift A.subtype (zpowersHom G g) (by
    intro k
    ext a
    exact MulAut.conjNormal_apply (g ^ k.toAdd) a)

theorem cyclicSemidirectToGroup_apply (A : Subgroup G) [A.Normal] (g : G)
    (s : CyclicAbelianSemidirect A g) :
    cyclicSemidirectToGroup A g s = (s.left : G) * g ^ s.right.toAdd := rfl

/-- Expansion and the actual nonzero character image make this actual
semidirect-product homomorphism injective. No splitting or growth premise is assumed. -/
theorem cyclicSemidirectToGroup_injective (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0) : Function.Injective (cyclicSemidirectToGroup A g) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro s hs
  change cyclicSemidirectToGroup A g s = 1 at hs
  rw [cyclicSemidirectToGroup_apply] at hs
  have hp : g ^ s.right.toAdd ∈ A := by
    rw [eq_inv_of_mul_eq_one_right hs]
    exact A.inv_mem s.left.property
  have hk := (expanding_zpow_mem_abelian_iff A g ψ ν hν hψ x hx _).mp hp
  have hright : s.right = 1 := Multiplicative.toAdd.injective hk
  have hleft : s.left = 1 := by
    apply Subtype.ext
    change (s.left : G) = 1
    simpa only [hk, zpow_zero, mul_one] using hs
  apply SemidirectProduct.ext
  · exact hleft
  · exact hright

end Vtlean.Finitary
