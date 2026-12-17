/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Volume

/-! Gupta's spacing argument in GrowthGap.GrowthBalls, stopped before
a proper ball. The ambient group and the generated subgroup may be finite. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {n L D : ℕ} {a : ℝ}

/-- Three steps suffice for one more translate of the whole marking. -/
theorem before_shell (s : Alphabet S)
    (miss : ¬ ∀ x ∈ gen S, x ∈ S^(n+1)) :
    (S^n).card + S.card ≤ (S^(n+3)).card := by
  have step : ¬ S^(n+1+1) ⊆ S^(n+1) := fun h => miss (Squared.stable_ball s h)
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp step
  let T := S.image (fun y => x*y)
  have dis : Disjoint (S^n) T := by
    rw [Finset.disjoint_left]
    intro z hz ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    apply out
    rw [pow_succ]
    simpa using mul_mem_mul hz (s.inv y hy)
  have sub : T ⊆ S^(n+3) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [pow_succ]
    exact mul_mem_mul hx hy
  have c := card_le_card (Finset.union_subset
    (pow_subset_pow_right s.unit (by omega : n ≤ n+3)) sub)
  rw [card_union_of_disjoint dis] at c
  have eq : T.card = S.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  rwa [eq] at c

theorem before_spaced (s : Alphabet S) (miss : ¬ ∀ x ∈ gen S, x ∈ S^L)
    (room : 3*n ≤ L) :
    (n+1)*S.card ≤ (S^(3*n+1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ¬ ∀ x ∈ gen S, x ∈ S^(3*n+1+1) :=
      fun c => miss (fun x hx => s.pad (c x hx) (by omega))
    rw [show 3*(n+1)+1 = 3*n+1+3 by omega,add_mul,one_mul]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (before_shell s h)

/-- No infinite-group hypothesis or upper bound on the marking is used. -/
theorem escape_mass (s : Alphabet S) (miss : ¬ ∀ x ∈ gen S, x ∈ S^L)
    (room : L < D) :
    98 + log ((L:ℝ)+1) ≤ mass S D := by
  let n := L / 3
  have e := (before_spaced s miss (n := n) (by unfold n; omega)).trans
    (card_le_card (pow_subset_pow_right s.unit (show 3*n+1 ≤ D by unfold n; omega)))
  have t : (n:ℝ)+1 ≤ ((S^D).card:ℝ) / S.card := by
    apply (le_div_iff₀ (pos_size s)).mpr
    exact_mod_cast e
  have fit : (L:ℝ)+1 ≤ 3*((n:ℝ)+1) := by
    exact_mod_cast (show L+1 ≤ 3*(n+1) by unfold n; omega)
  have big := log_le_log (by positivity) fit
  rw [log_mul (by norm_num) (by positivity)] at big
  rw [mass_eq s]
  linarith [log_le_log (by positivity) t,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem escape_power (s : Alphabet S) (miss : ¬ ∀ x ∈ gen S, x ∈ S^⌊(D:ℝ)^a⌋₊)
    (room : ⌊(D:ℝ)^a⌋₊ < D) :
    98 + a * log D ≤ mass S D := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have t := log_le_log (rpow_pos_of_pos dp a) (Nat.lt_floor_add_one ((D:ℝ)^a)).le
  rw [log_rpow dp] at t
  exact (add_le_add_right t _).trans (escape_mass s miss room)

end BGT.Gap.Power
