/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Perfect
public import GrowthGap.RelativeImage

/-! The mod-prime action criterion makes an earlier derived group
nilpotent modulo the terminal subgroup. Starting the ascent there
keeps its radius within the same exponent as the stabilization test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped Pointwise commutatorElement

open Finset BGT.Layers Length

variable {G : Type} [Group G] {A H : Subgroup G}

/-- An unspecified finite number of commutators suffices on a finitely
generated layer. Its exponent may depend on the entire layer. -/
theorem reach_bracket [A.Normal] [Module.Finite ℤ (Layer A)]
    (act : ∀ p : ℕ, p.Prime → trivialMod H A p) :
    ∃ k, down H A k ≤ ⁅A,A⁆ := by
  have deep (p : ℕ) (hp : p.Prime) (k : ℕ) : down H A k ≤ layerPowers A p k := by
    induction k with
    | zero =>
      intro x hx
      exact ⟨hx,by rw [powers,pow_zero,one_smul]; trivial⟩
    | succ k ih =>
      rw [down,commutator_comm]
      exact le_sup_right.trans ((act p hp).descend ih)
  obtain ⟨k,h⟩ := uniform_separation (Layer A)
  refine ⟨k,?_⟩
  intro x hx
  have xa := down_le (show H ≤ Subgroup.normalizer A from le_normalizer_of_normal) k hx
  apply zero_symbol (x := ⟨x,xa⟩)
  apply h
  intro p hp
  obtain ⟨_,mem⟩ := deep p hp k hx
  exact mem

variable [DecidableEq G] {S : Finset G} {m D i : ℕ}

theorem early_budget (mp : 1 ≤ m) :
    (2*4^fee m)*(50*m*m^3) ≤ 6400*m^22 := by
  have high : 4^fee m ≤ 64*m^18 := by
    have b := Nat.pow_log_le_self 2 (Nat.ne_of_gt mp)
    calc
      4^fee m = 64 * (2^(Nat.log 2 m))^18 := by
        rw [fee,pow_add,mul_comm _ (4^3),← pow_mul,show 4^3 = (64:ℕ) by decide,
          show (4:ℕ) = 2^2 by decide,← pow_mul,show 2*(9*Nat.log 2 m) = Nat.log 2 m *18 by ring]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 high)).trans_eq (by ring)

namespace Thin

variable (h : Thin S m D)
include h

theorem reach (room : 4096*m^22 ≤ D) (le : i ≤ terminalDepth m) :
    ∃ k, down (Subgroup.derivedSeries G (fee m)) (Subgroup.derivedSeries G (fee m)) k ≤
      Subgroup.derivedSeries G i := by
  induction i with
  | zero => exact ⟨0,le_top⟩
  | succ i ih =>
    have fit : width m i*m+3 ≤ D :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_mono m (by omega))) _).trans
        (generator_budget h.pos room)
    obtain ⟨_,act⟩ := h.actions fit
    obtain ⟨k,hk⟩ := ih (by omega)
    obtain ⟨j,hj⟩ := reach_bracket act
    refine ⟨k+j,?_⟩
    rw [down_add]
    exact (down_mono le_rfl hk j).trans hj

theorem early_finite_down (room : 4096*m^22 ≤ D)
    (fin : Finite (Subgroup.derivedSeries G (terminalDepth m))) :
    FiniteDown (derivedAt (gen S) (fee m)) := by
  rw [h.derived_eq]
  obtain ⟨k,hk⟩ := h.reach room le_rfl
  exact ⟨k,Finite.of_injective _ (Subgroup.inclusion_injective hk)⟩

theorem finite_end (two : 2 ≤ m) (room : 6400*m^22 ≤ D)
    (fin : Finite (Subgroup.derivedSeries G (terminalDepth m))) :
    PowerRank (⊤ : Subgroup G) m ∧ Virtual (⊤ : Subgroup G) := by
  have small : 4096*m^22 ≤ D := by omega
  have low := h.early_finite_down small fin
  let b := 2*4^fee m
  have bp : 1 ≤ b := by change 0 < b; unfold b; positivity
  have size : 2*m*4^fee m = b*m := by unfold b; ring
  have lt : fee m ≤ terminalDepth m := by rw [depth_split]; omega
  have fit : (2*m*4^fee m)*m+3 ≤ D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_mono m lt)) _).trans
      (generator_budget h.pos small)
  obtain ⟨n,series⟩ := derived_series h.alphabet h.pos fit h.relative low size.le
  rw [pow_mul] at series
  have bd := derived_budget h.alphabet h.pos two bp (Nat.pow_le_pow_left two _)
    ((early_budget h.pos).trans room) h.relative
  obtain ⟨_,hi,_,rk,v⟩ := bd.lift series
  rw [h.top] at rk v
  exact ⟨rk.mono hi,v⟩

theorem virtually_nilpotent (two : 2 ≤ m) (room : 6400*m^22 ≤ D)
    (fin : Finite (Subgroup.derivedSeries G (terminalDepth m))) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨K,_,fi,nil⟩ := (h.finite_end two room fin).2
  exact ⟨K,nil,fi.finiteIndex⟩

/-- The kernel may be infinite. For any epimorphism it suffices that the
image of the terminal subgroup be finite. -/
theorem image_vn {F : Type} [Group F] (q : G →* F) (sur : Function.Surjective q)
    (two : 2 ≤ m) (room : 6400*m^22 ≤ D)
    (fin : Finite ((Subgroup.derivedSeries G (terminalDepth m)).map q)) :
    Group.IsVirtuallyNilpotent F := by
  classical
  have t : Thin (S.image q) m D := by
    refine ⟨alpha_image q h.alphabet,?_,h.pos,?_⟩
    · rw [gen_image,h.top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
    rw [← image_pow]
    exact card_image_le.trans_lt h.cap
  rw [Subgroup.map_derivedSeries_eq sur] at fin
  exact t.virtually_nilpotent two room fin

theorem quotient (two : 2 ≤ m) (room : 6400*m^22 ≤ D) :
    Group.IsVirtuallyNilpotent (G ⧸ Subgroup.derivedSeries G (terminalDepth m)) := by
  apply h.image_vn _ (QuotientGroup.mk'_surjective _) two room
  let P := Subgroup.derivedSeries G (terminalDepth m)
  have e : P.map (QuotientGroup.mk' P) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  rw [e]
  infer_instance

end Thin

/-- A perfect-by-virtually-nilpotent reduction at a single radius. -/
theorem perfect_quotient (s : Alphabet S) (top : gen S = ⊤) (two : 2 ≤ m)
    (room : 6400*m^22 ≤ D) (cap : (S^D).card < 2^m) :
    let P := Subgroup.derivedSeries G (terminalDepth m)
    ⁅P,P⁆ = P ∧ Group.FG P ∧ Group.IsVirtuallyNilpotent (G ⧸ P) ∧
      (Finite P → Group.IsVirtuallyNilpotent G) := by
  have thin : Thin S m D := ⟨s,top,by omega,cap⟩
  have r : 4096*m^22 ≤ D := by omega
  exact ⟨thin.perfect r,thin.fg r,thin.quotient two room,thin.virtually_nilpotent two room⟩

end BGT.Gap.Power
