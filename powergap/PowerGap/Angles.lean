/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LayersCost
public import PowerGap.Reentry

/-! Conjugations and brackets produce an alphabet with tiny full
displacements. The proof adapts the angular contraction of
GrowthGap.SquareKernel to an independent volume budget w. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.TowerRoom
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

set_option exponentiation.threshold 25000000

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {w z n L k i j : ℕ}

variable (h : TowerRoom L w z n) (M : Compression S L k) (s : Alphabet S)
  (sub : T ⊆ S^z) (near : ∀ x ∈ T, M.Z.Near x (1/100))

include h s sub near

theorem start_angle (hj : j ≤ L) :
    ∀ x ∈ spin S T j, M.Z.Near x (angle L 0) := by
  have room := h.room
  have seed := h.seed_len
  intro x hx
  obtain ⟨y,hy,g,hg,rfl⟩ := mem_spin.mp hx
  have gy := inv_power s.inv hy
  have a := M.Z.near_conj (by omega : j ≤ L^5020)
    (s.pad (sub hg) (by omega : z ≤ L^5020)) gy
    (mem_power_le s.unit (sub hg) gy (by omega)) (near _ hg) (by norm_num)
  rw [inv_inv,← mul_assoc] at a
  apply M.Z.near_mono a
  apply le_trans _ (Squared.angle_initial L)
  have c : 4*((3*L:ℕ):ℝ)*((L:ℝ)^1600)⁻¹ ≤ 1/1000 := by
    have big := h.big_cast
    have p : 0 < (L:ℝ) := by linarith
    apply h.angle_cost.trans
    field_simp
    have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) big 2
    have e := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 150)
    linarith only [d,e]
  have le : 2*(j:ℝ) ≤ 4*((3*L:ℕ):ℝ) := by exact_mod_cast (show 2*j ≤ 4*(3*L) by omega)
  linarith only [c,mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ((L:ℝ)^1600)⁻¹)]

theorem decay (hi : i ≤ n) (lim : j+(i+1)*w ≤ L) :
    ∀ x ∈ spin S (tier S (spin S T w) w i) j, M.Z.Near x (angle L i) := by
  have room := h.room
  have big : 16 ≤ (L:ℝ) := by linarith only [h.big_cast]
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add,one_mul] at lim
    intro x hx
    exact start_angle h M s sub near lim _ (spin_comp s hx)
  | succ i ih =>
    rw [Nat.succ_mul (i+1)] at lim
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := spun_tier s hx
    have inc := h.spin_len s sub (by omega : i ≤ n+1) (by omega : j+w ≤ L)
    have rot := ih (j := j+w) (by omega) (by omega)
    simp only [twist,inv_one,mul_one,one_mul]
    apply M.Z.near_mono (M.Z.near_bracket (by omega : 2*(3*L) ≤ L^5020)
      (inc hu) (inc hv) (rot _ hu) (rot _ hv) (angle_nonneg _ _))
    exact (add_le_add le_rfl h.angle_cost).trans (angle_step big _)

theorem all_small :
    ∀ y ∈ tier S (spin S T w) w (n+1), len (M.O.b y) ≤ ((L:ℝ)^22)⁻¹ := by
  have lim := h.sums
  rw [Nat.succ_mul (n+1)] at lim
  have rot := decay h M s sub near le_rfl (by omega : 0+w+(n+1)*w ≤ L)
  have inc := h.spin_len s sub (by omega : n ≤ n+1) (by omega : 0+w ≤ L)
  have endpt := Squared.angle_final (by linarith only [h.big_cast] : 16 ≤ (L:ℝ)) h.depth
  intro y hy
  have y' : y ∈ spin S (tier S (spin S T w) w (n+1)) 0 := spin_base s hy
  obtain ⟨u,hu,v,hv,rfl⟩ := spun_tier s y'
  simp only [twist,inv_one,mul_one,one_mul]
  exact h.last_small M (inc hu) (inc hv) (M.Z.near_mono (rot _ hu) endpt)
    (M.Z.near_mono (rot _ hv) endpt)

theorem reentry :
    (tier S (spin S T w) w (n+1))^(2*L^5021) ⊆ S^(2*L^5020) := by
  have r := h.room
  exact M.restart h.big ((h.tier_len s sub le_rfl).trans
    (pow_subset_pow_right s.unit (by omega))) (all_small h M s sub near)

end BGT.Gap.Power.TowerRoom
