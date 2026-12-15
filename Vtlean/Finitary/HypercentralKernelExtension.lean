import Vtlean.Finitary.VirtualNilpotentTransport

/-! # Nilpotent extensions through kernels of bounded central depth -/

namespace Vtlean.Finitary

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Entering the `m`th upper central term makes the lower central series
vanish after at most `m` additional commutators. -/
theorem lowerCentralSeries_add_eq_bot_of_le_upper {c m : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries c ≤ Subgroup.upperCentralSeries G m) :
    (⊤ : Subgroup G).lowerCentralSeries (c + m) = ⊥ := by
  induction m generalizing c with
  | zero => simpa only [Nat.add_zero, Subgroup.upperCentralSeries_zero, le_bot_iff] using h
  | succ m ih =>
    have hnext : (⊤ : Subgroup G).lowerCentralSeries (c + 1) ≤
        Subgroup.upperCentralSeries G m := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono h le_rfl).trans
        (Subgroup.commutator_upperCentralSeries_top_le G m)
    simpa only [Nat.add_assoc, Nat.add_comm 1 m] using ih hnext

/-- The lower central series enters the actual kernel once the target's
lower central series vanishes; surjectivity is unnecessary. -/
theorem lowerCentralSeries_le_ker_of_target_eq_bot (f : G →* H) {c : ℕ}
    (h : (⊤ : Subgroup H).lowerCentralSeries c = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries c ≤ f.ker := by
  apply (Subgroup.map_eq_bot_iff _).mp
  rw [Subgroup.map_lowerCentralSeries, ← le_bot_iff]
  exact (Subgroup.lowerCentralSeries_mono c le_top).trans_eq h

/-- A kernel contained in an actual finite upper-central term adds at most
that many steps to a nilpotent target's lower central series. -/
theorem lowerCentralSeries_eq_bot_of_hypercentral_kernel (f : G →* H) (m : ℕ)
    (hker : f.ker ≤ Subgroup.upperCentralSeries G m) [Group.IsNilpotent H] :
    (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass H + m) = ⊥ :=
  lowerCentralSeries_add_eq_bot_of_le_upper
    ((lowerCentralSeries_le_ker_of_target_eq_bot f
      (Subgroup.lowerCentralSeries_nilpotencyClass (G := H))).trans hker)

/-- Bounded hypercentral kernels preserve nilpotence on pullback. -/
theorem nilpotent_of_hypercentral_kernel (f : G →* H) (m : ℕ)
    (hker : f.ker ≤ Subgroup.upperCentralSeries G m) [Group.IsNilpotent H] :
    Group.IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨_, lowerCentralSeries_eq_bot_of_hypercentral_kernel f m hker⟩

/-- The actual nilpotency-class bound is additive in the target class and
the kernel's upper-central depth. -/
theorem nilpotencyClass_le_of_hypercentral_kernel (f : G →* H) (m : ℕ)
    (hker : f.ker ≤ Subgroup.upperCentralSeries G m) [Group.IsNilpotent H] :
    Group.nilpotencyClass G ≤ Group.nilpotencyClass H + m := by
  have := nilpotent_of_hypercentral_kernel f m hker
  exact (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mp
    (lowerCentralSeries_eq_bot_of_hypercentral_kernel f m hker)

/-- Upper-central depth restricts along an injective group homomorphism. -/
theorem comap_upperCentralSeries_le_of_injective (f : G →* H)
    (hf : Function.Injective f) (m : ℕ) :
    (Subgroup.upperCentralSeries H m).comap f ≤ Subgroup.upperCentralSeries G m := by
  induction m with
  | zero => simpa only [Subgroup.upperCentralSeries_zero, MonoidHom.comap_bot,
      (MonoidHom.ker_eq_bot_iff f).mpr hf] using (le_rfl : (⊥ : Subgroup G) ≤ ⊥)
  | succ m ih =>
    intro x hx
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    change f ⁅x, y⁆ ∈ Subgroup.upperCentralSeries H m
    rw [map_commutatorElement]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx (f y)

/-- The preimage of a VN group is VN when the kernel has a bounded actual
upper-central depth. The selected finite-index subgroup is constructed. -/
theorem isVirtuallyNilpotent_of_hypercentral_kernel (f : G →* H) (m : ℕ)
    (hker : f.ker ≤ Subgroup.upperCentralSeries G m)
    (hVN : Group.IsVirtuallyNilpotent H) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hnil, hindex⟩ := hVN
  have := hnil
  have := hindex
  refine ⟨N.comap f, ?_, finiteIndex_comap N f⟩
  apply nilpotent_of_hypercentral_kernel (f.subgroupComap N) m
  intro x hx
  apply comap_upperCentralSeries_le_of_injective (N.comap f).subtype Subtype.val_injective m
  have hx' : x.val ∈ f.ker := congrArg Subtype.val hx
  exact hker hx'

end Vtlean.Finitary
