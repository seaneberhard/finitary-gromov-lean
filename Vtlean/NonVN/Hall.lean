import Vtlean.NonVN.Ascent

/-!
# Nilpotence above a nilpotent normal subgroup

Repeated commutators are controlled using the three subgroups lemma.
The argument only needs nilpotence after dividing by the commutator
subgroup of the kernel.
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

variable {A B C D : Subgroup G}

theorem rotate [D.Normal] (h₁ : ⁅⁅B,C⁆,A⁆ ≤ D) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ D) :
    ⁅⁅A,B⁆,C⁆ ≤ D := by
  have h (H : Subgroup G) : H ≤ D ↔ H.map (QuotientGroup.mk' D) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  rw [h,map_commutator,map_commutator] at h₁ h₂ ⊢
  exact commutator_commutator_eq_bot_of_rotate h₁ h₂

theorem join_comm [D.Normal] (ha : ⁅A,C⁆ ≤ D) (hb : ⁅B,C⁆ ≤ D) :
    ⁅A ⊔ B,C⁆ ≤ D := by
  have h (H : Subgroup G) : ⁅H,C⁆ ≤ D ↔
      H.map (QuotientGroup.mk' D) ≤ centralizer (C.map (QuotientGroup.mk' D) : Set _) := by
    rw [←commutator_eq_bot_iff_le_centralizer,←map_commutator,Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [h] at ha hb ⊢
  rw [Subgroup.map_sup]
  exact sup_le ha hb

/-- Repeated commutation with the ambient subgroup L. -/
def iterate (L A : Subgroup G) : ℕ → Subgroup G
  | 0 => A
  | n+1 => ⁅iterate L A n,L⁆

theorem iterate_succ (L A : Subgroup G) (n : ℕ) :
    iterate L A (n+1) = iterate L ⁅A,L⁆ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih,←iterate]

theorem iterate_add (L A : Subgroup G) (m n : ℕ) :
    iterate L A (m+n) = iterate L (iterate L A m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,iterate,ih,←iterate]

theorem iterate_mono (L : Subgroup G) {A B : Subgroup G} (h : A ≤ B) (n : ℕ) :
    iterate L A n ≤ iterate L B n := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih le_rfl

instance iterate_normal [A.Normal] [B.Normal] (n : ℕ) : (iterate A B n).Normal := by
  induction n with
  | zero => exact ‹B.Normal›
  | succ n ih =>
    rw [iterate]
    infer_instance

theorem iterate_le [A.Normal] (n : ℕ) : iterate ⊤ A n ≤ A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (commutator_le_left _ _).trans ih

theorem iterate_join [A.Normal] [B.Normal] (n : ℕ) :
    iterate ⊤ (A ⊔ B) n ≤ iterate ⊤ A n ⊔ iterate ⊤ B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate,iterate,iterate]
    exact (commutator_mono ih le_rfl).trans (join_comm le_sup_left le_sup_right)

theorem commute_iterate [A.Normal] [B.Normal] [D.Normal] (n m : ℕ)
    (ha : ⁅iterate ⊤ A n,B⁆ ≤ D) (hb : ⁅A,iterate ⊤ B m⁆ ≤ D) :
    iterate ⊤ ⁅A,B⁆ (n+m) ≤ D := by
  induction n generalizing A B m with
  | zero =>
    rw [zero_add]
    exact (iterate_le _).trans ha
  | succ n ih =>
    induction m generalizing B with
    | zero => exact (iterate_le _).trans hb
    | succ m jh =>
      have hj : ⁅⁅A,B⁆,(⊤ : Subgroup G)⁆ ≤ ⁅⁅A,(⊤ : Subgroup G)⁆,B⁆ ⊔ ⁅A,⁅B,(⊤ : Subgroup G)⁆⁆ := by
        apply rotate
        · rw [commutator_comm]
          exact le_sup_right
        · rw [commutator_comm (⊤ : Subgroup G) A]
          exact le_sup_left
      rw [show n+1+(m+1) = (n+1+m)+1 by omega,iterate_succ]
      apply (iterate_mono _ hj _).trans
      apply (iterate_join _).trans
      apply sup_le
      · rw [show n+1+m = n+(m+1) by omega]
        rw [iterate_succ] at ha
        exact ih (m+1) ha ((commutator_mono (commutator_le_left A ⊤) le_rfl).trans hb)
      · rw [iterate_succ] at hb
        exact jh ((commutator_mono le_rfl (commutator_le_left B ⊤)).trans ha) hb

theorem hall_layers [N.Normal] {m : ℕ} (h : iterate ⊤ N m ≤ ⁅N,N⁆) (j : ℕ) :
    ∃ n, iterate ⊤ (N.lowerCentralSeries j) n ≤ N.lowerCentralSeries (j+1) := by
  induction j with
  | zero => exact ⟨m,h⟩
  | succ j ih =>
    obtain ⟨n,hn⟩ := ih
    rw [Subgroup.lowerCentralSeries_succ N j]
    refine ⟨n+m,commute_iterate n m (commutator_mono hn le_rfl) ?_⟩
    apply (commutator_mono le_rfl h).trans
    rw [commutator_comm]
    apply rotate
    · rw [commutator_comm N (N.lowerCentralSeries j)]
      exact le_rfl
    · exact le_rfl

theorem hall [N.Normal] (hN : Group.IsNilpotent N)
    (hc : commutator G ≤ N) {m : ℕ} (h : iterate ⊤ N m ≤ ⁅N,N⁆) : Group.IsNilpotent G := by
  have he (j : ℕ) : ∃ n, (⊤ : Subgroup G).lowerCentralSeries n ≤ N.lowerCentralSeries j := by
    induction j with
    | zero => exact ⟨1,hc⟩
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨s,hs⟩ := hall_layers h j
      refine ⟨n+s,le_trans ?_ hs⟩
      have hh (i) : (⊤ : Subgroup G).lowerCentralSeries (n+i) =
          iterate ⊤ ((⊤ : Subgroup G).lowerCentralSeries n) i := by
        induction i with
        | zero => rfl
        | succ i hi => rw [←Nat.add_assoc,Subgroup.lowerCentralSeries_succ,hi,←iterate]
      rw [hh]
      exact iterate_mono _ hn s
  obtain ⟨n,hn⟩ := he (Group.nilpotencyClass N)
  rw [lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl] at hn
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n,bot_unique hn⟩

theorem map_iterate (f : G →* H) (A L : Subgroup G) (n : ℕ) :
    (iterate L A n).map f = iterate (L.map f) (A.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,map_commutator,ih,←iterate]

theorem hall_relative (hle : N ≤ K) (hn : (N.subgroupOf K).Normal)
    (hN : Group.IsNilpotent N) (hc : ⁅K,K⁆ ≤ N)
    {m : ℕ} (h : iterate K N m ≤ ⁅N,N⁆) : Group.IsNilpotent K := by
  have hi := K.subtype_injective
  apply hall (N:=N.subgroupOf K) (m:=m)
    ((Group.isNilpotent_congr (subgroupOfEquivOfLe hle)).mpr hN)
  · rw [←map_le_map_iff_of_injective hi,map_subtype_commutator,map_subgroupOf_eq_of_le hle]
    exact hc
  · rw [←map_le_map_iff_of_injective hi,map_iterate,map_commutator,
      map_subgroupOf_eq_of_le hle,←MonoidHom.range_eq_map,range_subtype]
    exact h

end Extension

end Vtlean.NonVN
