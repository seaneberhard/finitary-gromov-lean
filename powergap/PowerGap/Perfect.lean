/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Stop

/-! Under an absolute cap at radius 4096 m²², the derived series is
stationary at a term with generators in the ball of radius 2048 m²¹. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped Pointwise commutatorElement

open Length Finset

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {m D i : ℕ}

def terminalDepth (m : ℕ) := 10*Nat.log 2 m + 5

theorem depth_split (m : ℕ) :
    terminalDepth m = fee m + (Nat.log 2 m + 1) + 1 := by
  unfold terminalDepth fee
  omega

theorem depth_bound (mp : 1 ≤ m) : 4^terminalDepth m ≤ 1024 * m^20 := by
  have b := Nat.pow_log_le_self 2 (Nat.ne_of_gt mp)
  calc
    4^terminalDepth m = 1024 * (2^(Nat.log 2 m))^20 := by
      rw [terminalDepth,pow_add,mul_comm _ (4^5),← pow_mul,show 4^5 = (1024:ℕ) by decide,
        show (4:ℕ) = 2^2 by decide,← pow_mul,show 2*(10*Nat.log 2 m) = Nat.log 2 m *20 by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)

theorem width_bound (mp : 1 ≤ m) : width m (terminalDepth m) ≤ 2048*m^21 :=
  (Nat.mul_le_mul_left (2*m) (depth_bound mp)).trans_eq (by ring)

theorem generator_budget (mp : 1 ≤ m) (room : 4096*m^22 ≤ D) :
    width m (terminalDepth m)*m+3 ≤ D := by
  have t := Nat.mul_le_mul_right m (width_bound mp)
  rw [mul_assoc 2048,← pow_succ] at t
  change width m (terminalDepth m)*m ≤ 2048*m^22 at t
  have : 0 < m^22 := by positivity
  omega

theorem product_budget (mp : 1 ≤ m) (room : 4096*m^22 ≤ D) :
    width m (fee m + (Nat.log 2 m+1))*2^(Nat.log 2 m+1) ≤ D := by
  have l := (width_mono m (Nat.le_succ (fee m + (Nat.log 2 m+1)))).trans
    ((congrArg (width m) (depth_split m)).ge.trans (width_bound mp))
  rw [pow_succ]
  apply le_trans _ room
  exact (Nat.mul_le_mul l (Nat.mul_le_mul_right 2
    (Nat.pow_log_le_self _ (Nat.ne_of_gt mp)))).trans_eq (by ring)

namespace Thin
variable (h : Thin S m D)
include h

theorem short (room : 4096*m^22 ≤ D) (le : i ≤ terminalDepth m) :
    ∃ T : Finset G, Alphabet T ∧ T ⊆ S^(2048*m^21) ∧ gen T = Subgroup.derivedSeries G i := by
  have fit : width m i*m+3 ≤ D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_mono m le)) _).trans
      (generator_budget h.pos room)
  obtain ⟨j,_,sz,T,t,ts,e⟩ := h.early fit
  have b := (width_mono m le).trans (width_bound h.pos)
  exact ⟨T,t,ts.trans (pow_subset_pow_right h.alphabet.unit (by omega)),e⟩

theorem stationary_at (room : 4096*m^22 ≤ D) :
    Subgroup.derivedSeries G (terminalDepth m + 1) = Subgroup.derivedSeries G (terminalDepth m) := by
  have g := generator_budget h.pos room
  rw [depth_split] at g ⊢
  exact h.stabilize (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le g (product_budget h.pos room)

theorem perfect (room : 4096*m^22 ≤ D) :
    ⁅Subgroup.derivedSeries G (terminalDepth m),Subgroup.derivedSeries G (terminalDepth m)⁆ =
      Subgroup.derivedSeries G (terminalDepth m) := h.stationary_at room

theorem fg (room : 4096*m^22 ≤ D) :
    Group.FG (Subgroup.derivedSeries G (terminalDepth m)) := by
  obtain ⟨T,_,_,e⟩ := h.short room le_rfl
  rw [← e]
  exact gen_fg T

end Thin

/-- The perfect subgroup here is characteristic and the quotient is
soluble. There are short generators of every earlier derived term. -/
theorem perfect_reduction (s : Alphabet S) (top : gen S = ⊤) (mp : 1 ≤ m)
    (room : 4096*m^22 ≤ D) (cap : (S^D).card < 2^m) :
    let d := terminalDepth m
    let P := Subgroup.derivedSeries G d
    ⁅P,P⁆ = P ∧ Group.FG P ∧
      ∀ i ≤ d, ∃ T : Finset G, Alphabet T ∧ T ⊆ S^(2048*m^21) ∧ gen T = Subgroup.derivedSeries G i := by
  have h : Thin S m D := ⟨s,top,mp,cap⟩
  exact ⟨h.perfect room,h.fg room,fun _ => h.short room⟩

end BGT.Gap.Power
