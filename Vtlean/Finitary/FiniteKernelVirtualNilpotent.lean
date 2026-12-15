import Vtlean.Finitary.VirtualNilpotentTransport
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Fintype.EquivFin

/-! # Actual finite normal kernels do not change virtual nilpotence -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- A finite subgroup has finite preimage under a homomorphism with finite kernel. -/
theorem finite_comap_of_finite_kernel (f : G →* H) [Finite f.ker]
    (N : Subgroup H) [Finite N] : Finite (N.comap f) := by
  let r := f.subgroupComap N
  let j : r.ker → f.ker := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
  have : Finite r.ker := Finite.of_injective j (by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : f.ker => z.val) hxy)
  exact (MonoidHom.finite_iff_finite_ker_range r).mpr ⟨inferInstance, inferInstance⟩

/-- Composing actual finite-kernel maps again gives a finite kernel. -/
theorem finite_kernel_comp {K : Type*} [Group K] (f : G →* H) (g : H →* K)
    [Finite f.ker] [Finite g.ker] : Finite (g.comp f).ker := by
  rw [← MonoidHom.comap_ker]
  exact finite_comap_of_finite_kernel f g.ker

/-- The kernel of conjugation on an actual normal subgroup centralizes every
element of that subgroup. -/
theorem commute_of_mem_conjNormal_ker (N : Subgroup G) [N.Normal]
    {g x : G} (hg : g ∈ (MulAut.conjNormal : G →* MulAut N).ker) (hx : x ∈ N) :
    g * x = x * g := by
  have hconj : g * x * g⁻¹ = x := by
    simpa using congrArg (fun σ : MulAut N => (σ ⟨x, hx⟩ : G)) hg
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- Conjugation on a finite normal subgroup has an actual finite-index kernel. -/
theorem finiteIndex_conjNormal_ker (N : Subgroup G) [N.Normal] [Finite N] :
    (MulAut.conjNormal : G →* MulAut N).ker.FiniteIndex := by
  have : Finite (MulAut N) := inferInstance
  exact Subgroup.finiteIndex_ker _

/-- A finite conjugation image on a normal subgroup, together with a VN
quotient, makes the whole group VN. Centralizing that subgroup first gives
an actual central kernel on the selected finite-index subgroup. -/
theorem isVirtuallyNilpotent_of_finite_conjugation_image (N : Subgroup G) [N.Normal]
    [Finite (MulAut.conjNormal : G →* MulAut N).range]
    (hQ : Group.IsVirtuallyNilpotent (G ⧸ N)) : Group.IsVirtuallyNilpotent G := by
  let C := (MulAut.conjNormal : G →* MulAut N).ker
  have : C.FiniteIndex := Subgroup.finiteIndex_ker _
  apply isVirtuallyNilpotent_of_finiteIndex C
  apply isVirtuallyNilpotent_of_central_kernel ((QuotientGroup.mk' N).comp C.subtype) _ hQ
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  have hx' : x.val ∈ N := (QuotientGroup.eq_one_iff x.val).mp hx
  exact commute_of_mem_conjNormal_ker N y.property hx'

/-- In a non-VN group with VN quotient, the actual conjugation image on
the normal kernel must be infinite. -/
theorem infinite_conjugation_image_of_nonVN (N : Subgroup G) [N.Normal]
    (hG : ¬ Group.IsVirtuallyNilpotent G) (hQ : Group.IsVirtuallyNilpotent (G ⧸ N)) :
    Infinite (MulAut.conjNormal : G →* MulAut N).range := by
  cases finite_or_infinite (MulAut.conjNormal : G →* MulAut N).range with
  | inl hfin =>
      have := hfin
      exact False.elim (hG (isVirtuallyNilpotent_of_finite_conjugation_image N hQ))
  | inr hinf => exact hinf

/-- Pulling back a virtually nilpotent target across a finite kernel gives
a virtually nilpotent domain. Centralizing the finite kernel first makes
the restricted kernel central, and both selected indices are finite. -/
theorem isVirtuallyNilpotent_of_finite_kernel (f : G →* H) [Finite f.ker]
    (h : Group.IsVirtuallyNilpotent H) : Group.IsVirtuallyNilpotent G := by
  let C := (MulAut.conjNormal : G →* MulAut f.ker).ker
  have : C.FiniteIndex := finiteIndex_conjNormal_ker f.ker
  apply isVirtuallyNilpotent_of_finiteIndex C
  apply isVirtuallyNilpotent_of_central_kernel (f.comp C.subtype) _ h
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  have hx' : x.val ∈ f.ker := hx
  exact commute_of_mem_conjNormal_ker f.ker y.property hx'

/-- Surjective maps with finite kernel preserve and reflect actual virtual nilpotence. -/
theorem isVirtuallyNilpotent_finite_kernel_iff (f : G →* H)
    (hf : Function.Surjective f) [Finite f.ker] :
    Group.IsVirtuallyNilpotent G ↔ Group.IsVirtuallyNilpotent H :=
  ⟨isVirtuallyNilpotent_of_surjective f hf, isVirtuallyNilpotent_of_finite_kernel f⟩

/-- Removing an actual finite normal subgroup preserves and reflects virtual nilpotence. -/
theorem isVirtuallyNilpotent_quotient_finite_iff (N : Subgroup G) [N.Normal] [Finite N] :
    Group.IsVirtuallyNilpotent (G ⧸ N) ↔ Group.IsVirtuallyNilpotent G := by
  have : Finite (QuotientGroup.mk' N).ker := by
    simpa only [QuotientGroup.ker_mk'] using (inferInstance : Finite N)
  exact (isVirtuallyNilpotent_finite_kernel_iff (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)).symm

/-- In particular, failure of virtual nilpotence survives every finite normal quotient. -/
theorem nonVirtuallyNilpotent_quotient_finite (N : Subgroup G) [N.Normal] [Finite N]
    (h : ¬ Group.IsVirtuallyNilpotent G) : ¬ Group.IsVirtuallyNilpotent (G ⧸ N) :=
  fun hQ => h ((isVirtuallyNilpotent_quotient_finite_iff N).mp hQ)

/-- The finite-kernel reduction retains actual polycyclicity in the non-VN case. -/
theorem polycyclic_nonVN_quotient_finite (N : Subgroup G) [N.Normal] [Finite N]
    (hpoly : IsPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G) :
    IsPolycyclic (G ⧸ N) ∧ ¬ Group.IsVirtuallyNilpotent (G ⧸ N) :=
  ⟨IsPolycyclic.of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hpoly, nonVirtuallyNilpotent_quotient_finite N hnon⟩

end Vtlean.Finitary
