import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic

/-! # Actual central commutator characters in nilpotent representations -/

namespace Vtlean.Finitary

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- When all commutators with the specified actual image element are
central, their actual values form a homomorphism into the actual centre. -/
def centralCommutatorHom (ρ : G →* H) (t : H)
    (hc : ∀ g, ⁅ρ g, t⁆ ∈ Subgroup.center H) : G →* Subgroup.center H where
  toFun g := ⟨⁅ρ g, t⁆, hc g⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    change ⁅ρ (g * h), t⁆ = ⁅ρ g, t⁆ * ⁅ρ h, t⁆
    rw [map_mul, commutatorElement_mul_left_eq_conj_mul]
    have hh := Subgroup.mem_center_iff.mp (hc h) (ρ g)
    rw [hh]
    simp only [mul_assoc, mul_inv_cancel_left]
    exact Subgroup.mem_center_iff.mp (hc g) ⁅ρ h, t⁆

theorem centralCommutatorHom_apply (ρ : G →* H) (t : H)
    (hc : ∀ g, ⁅ρ g, t⁆ ∈ Subgroup.center H) (g : G) :
    (centralCommutatorHom ρ t hc g : H) = ⁅ρ g, t⁆ := rfl

/-- A nilpotent group whose actual image contains a noncentral element
has an actual noncentral image element which commutes with every image
element modulo the actual centre. The upper central series supplies it. -/
theorem nilpotent_exists_projectively_central_noncentral_image
    [Group.IsNilpotent G] (ρ : G →* H)
    (hnon : ∃ g, ρ g ∉ Subgroup.center H) :
    ∃ g, ρ g ∉ Subgroup.center H ∧ ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center H := by
  classical
  let P := (Subgroup.center H).comap ρ
  have hex : ∃ m : ℕ, ¬ Subgroup.upperCentralSeries G m ≤ P := by
    obtain ⟨m, hm⟩ := Group.IsNilpotent.nilpotent G
    refine ⟨m, ?_⟩
    intro hle
    obtain ⟨g, hg⟩ := hnon
    exact hg (hle (hm ▸ Subgroup.mem_top g))
  let m := Nat.find hex
  have hm : ¬ Subgroup.upperCentralSeries G m ≤ P := Nat.find_spec hex
  have hpos : 0 < m := by
    by_contra h
    have hz : m = 0 := by omega
    rw [hz, Subgroup.upperCentralSeries_zero] at hm
    exact hm bot_le
  have hprev : Subgroup.upperCentralSeries G (m - 1) ≤ P := by
    exact not_not.mp (Nat.find_min hex (by change m - 1 < m; omega))
  obtain ⟨g, hg, hgn⟩ : ∃ g, g ∈ Subgroup.upperCentralSeries G m ∧ g ∉ P := by
    simpa only [SetLike.le_def, not_forall, not_imp, exists_prop] using hm
  refine ⟨g, hgn, ?_⟩
  intro h
  have hg' : g ∈ Subgroup.upperCentralSeries G ((m - 1) + 1) := by
    rw [show (m - 1) + 1 = m by omega]
    exact hg
  have hcomm : ⁅g, h⁆ ∈ P := hprev (Subgroup.mem_upperCentralSeries_succ_iff.mp hg' h)
  have hinv := P.inv_mem hcomm
  rw [commutatorElement_inv] at hinv
  change ρ ⁅h, g⁆ ∈ Subgroup.center H at hinv
  simpa only [map_commutatorElement] using hinv

end Vtlean.Finitary
