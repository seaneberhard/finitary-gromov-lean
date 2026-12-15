import Vtlean.Finitary.VirtuallyPolycyclic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Virtually polycyclic extensions with finite kernel -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism with polycyclic kernel into a virtually polycyclic group
has virtually polycyclic domain. Its image need not be the entire codomain. -/
theorem isVirtuallyPolycyclic_of_polycyclic_ker (f : G →* H)
    (hker : IsPolycyclic f.ker) (hH : IsVirtuallyPolycyclic H) :
    IsVirtuallyPolycyclic G := by
  apply isVirtuallyPolycyclic_extension_of_polycyclic_kernel f.ker hker
  exact IsVirtuallyPolycyclic.of_injective (QuotientGroup.kerLift f)
    (QuotientGroup.kerLift_injective f) hH

/-- The kernel of the conjugation action centralizes the original kernel.
Consequently the restricted homomorphism has commutative kernel. -/
theorem conjugation_kernel_restriction_comm (f : G →* H) :
    let C := (MulAut.conjNormal (H := f.ker)).ker
    ∀ x y : (f.comp C.subtype).ker, x * y = y * x := by
  dsimp only
  intro x y
  let yN : f.ker := ⟨y.val.val, y.property⟩
  have hconj : MulAut.conjNormal (H := f.ker) x.val.val = 1 := x.val.property
  have hfix := congrArg (fun a : MulAut f.ker => a yN) hconj
  have hval := congrArg Subtype.val hfix
  change x.val.val * y.val.val * x.val.val⁻¹ = y.val.val at hval
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val * y.val.val = y.val.val * x.val.val
  exact (mul_inv_eq_iff_eq_mul).mp hval

/-- When the original kernel is finite, the kernel of the restriction to any
subgroup is finite as well, via its actual injection into the original kernel. -/
theorem finite_ker_restriction (f : G →* H) [Finite f.ker] (C : Subgroup G) :
    Finite (f.comp C.subtype).ker := by
  let j : (f.comp C.subtype).ker → f.ker := fun x => ⟨x.val.val, x.property⟩
  apply Finite.of_injective j
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : f.ker => (z : G)) hxy

/-- Finite kernels preserve virtual polycyclicity. The finite-index kernel of
the conjugation action has finite abelian kernel, hence polycyclic kernel. -/
theorem isVirtuallyPolycyclic_of_finite_ker (f : G →* H) [Finite f.ker]
    (hH : IsVirtuallyPolycyclic H) : IsVirtuallyPolycyclic G := by
  let C : Subgroup G := (MulAut.conjNormal (H := f.ker)).ker
  have : Finite (MulAut f.ker) := inferInstance
  have : C.FiniteIndex := inferInstance
  have : Finite (f.comp C.subtype).ker := finite_ker_restriction f C
  have hpoly : IsPolycyclic (f.comp C.subtype).ker :=
    isPolycyclic_of_fg_of_comm _ (conjugation_kernel_restriction_comm f)
  exact isVirtuallyPolycyclic_of_finiteIndex C
    (isVirtuallyPolycyclic_of_polycyclic_ker (f.comp C.subtype) hpoly hH)

/-- An extension of a virtually polycyclic quotient by a finite normal
subgroup is virtually polycyclic. -/
theorem isVirtuallyPolycyclic_extension_of_finite_kernel (N : Subgroup G)
    [N.Normal] [Finite N] (hQ : IsVirtuallyPolycyclic (G ⧸ N)) :
    IsVirtuallyPolycyclic G := by
  have : Finite (QuotientGroup.mk' N).ker := by
    simpa only [QuotientGroup.ker_mk'] using (inferInstance : Finite N)
  exact isVirtuallyPolycyclic_of_finite_ker (QuotientGroup.mk' N) hQ

/-- A finite normal subgroup does not affect virtual polycyclicity of its
quotient, in either direction. -/
theorem isVirtuallyPolycyclic_quotient_finite_iff (N : Subgroup G)
    [N.Normal] [Finite N] : IsVirtuallyPolycyclic (G ⧸ N) ↔ IsVirtuallyPolycyclic G :=
  ⟨isVirtuallyPolycyclic_extension_of_finite_kernel N,
    IsVirtuallyPolycyclic.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩

end Vtlean.Finitary
