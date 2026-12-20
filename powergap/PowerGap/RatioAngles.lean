/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioFrame
public import PowerGap.LayersCost

/-! The commutator descent uses only the frame on the enlarged marking. This is the variable-window version of PowerGap.Angles. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable {i : ℕ}

theorem last_small (h : TowerRoom L w z n) (V : Frame W L d C δ)
    (hx : x ∈ P.dom^(3*L)) (hy : y ∈ P.dom^(3*L))
    (ax : V.Z.Near x (((L:ℝ)^139)⁻¹)) (ay : V.Z.Near y (((L:ℝ)^139)⁻¹)) :
    len (V.O.b ((y*x)⁻¹*(x*y))) ≤ ((L:ℝ)^22)⁻¹ := by
  have r := V.room
  refine (Displacement.bracket_small V.Z V.keep (by omega : 3*L ≤ N)
    hx hy ax ay (by positivity)).trans ?_
  push_cast
  exact TowerRoom.last_cost h.big_cast

variable (h : TowerRoom L w z n) (V : Frame W L d C δ) (s : Alphabet P.dom)
  (sub : T ⊆ P.dom^z) (near : ∀ x ∈ T, V.Z.Near x (1/100))

include h s sub near

theorem start_angle (hj : j ≤ L) :
    ∀ x ∈ spin P.dom T j, V.Z.Near x (angle L 0) := by
  have room := V.room
  have seed := h.seed_len
  intro x hx
  obtain ⟨y,hy,g,hg,rfl⟩ := mem_spin.mp hx
  have gy := inv_power s.inv hy
  have a := V.Z.near_conj (by omega : j ≤ N)
    (s.pad (sub hg) (by omega : z ≤ N)) gy
    (mem_power_le s.unit (sub hg) gy (by omega)) (near _ hg) (by norm_num)
  rw [inv_inv,← mul_assoc] at a
  apply V.Z.near_mono a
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
    ∀ x ∈ spin P.dom (tier P.dom (spin P.dom T w) w i) j, V.Z.Near x (angle L i) := by
  have room := V.room
  have big : 16 ≤ (L:ℝ) := by linarith only [h.big_cast]
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add,one_mul] at lim
    intro x hx
    exact start_angle h V s sub near lim _ (spin_comp s hx)
  | succ i ih =>
    rw [Nat.succ_mul (i+1)] at lim
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := spun_tier s hx
    have inc := h.spin_len s sub (by omega : i ≤ n+1) (by omega : j+w ≤ L)
    have rot := ih (j := j+w) (by omega) (by omega)
    simp only [twist,inv_one,mul_one,one_mul]
    apply V.Z.near_mono (V.Z.near_bracket (by omega : 2*(3*L) ≤ N)
      (inc hu) (inc hv) (rot _ hu) (rot _ hv) (angle_nonneg _ _))
    exact (add_le_add le_rfl h.angle_cost).trans (angle_step big _)

theorem all_small :
    ∀ y ∈ tier P.dom (spin P.dom T w) w (n+1), len (V.O.b y) ≤ ((L:ℝ)^22)⁻¹ := by
  have lim := h.sums
  rw [Nat.succ_mul (n+1)] at lim
  have rot := decay h V s sub near le_rfl (by omega : 0+w+(n+1)*w ≤ L)
  have inc := h.spin_len s sub (by omega : n ≤ n+1) (by omega : 0+w ≤ L)
  have endpt := Squared.angle_final (by linarith only [h.big_cast] : 16 ≤ (L:ℝ)) h.depth
  intro y hy
  have y' : y ∈ spin P.dom (tier P.dom (spin P.dom T w) w (n+1)) 0 := spin_base s hy
  obtain ⟨u,hu,v,hv,rfl⟩ := spun_tier s y'
  simp only [twist,inv_one,mul_one,one_mul]
  exact last_small h V (inc hu) (inc hv) (V.Z.near_mono (rot _ hu) endpt)
    (V.Z.near_mono (rot _ hv) endpt)

end Frame

end BGT.Gap.Power.Ratio
