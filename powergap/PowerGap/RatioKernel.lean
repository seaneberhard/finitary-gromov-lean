/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioPad
public import PowerGap.RatioSeparated
public import PowerGap.RatioTower

/-! A nontrivial kernel with a small-displacement generating set at the last level. The retained cell lies in the kernel, which will also give the quotient volume bound. -/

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
variable (V : Frame W L d C δ)

variable {H X Y : Finset G}

structure Return (V : Frame W L d C δ) (T X Y : Finset G) (z : ℕ) : Prop where
  norm : gen P.dom ≤ Subgroup.normalizer (gen X)
  keep : T ⊆ X
  ne : ∃ x ∈ P.dom^z, x ∈ X ∧ x ≠ 1
  sub : X ⊆ P.dom^L
  sym : Alphabet Y
  last : Y ⊆ P.dom^L
  tiny : ∀ y ∈ Y, len (V.O.b y) ≤ ((L:ℝ)^22)⁻¹
  lift : ∀ {H : Finset G}, P.dom^L ⊆ H → ShortChain H (gen Y) → ShortChain H (gen X)

theorem kernel (h : TowerRoom L w z n) (zp : 2 ≤ z)
    (alphabet : Alphabet T) (sub : T ⊆ P.dom^2)
    (disp : ∀ x ∈ T, len (V.O.b x) ≤ 3*((L:ℝ)^24)⁻¹)
    (rot : ∀ x ∈ T, V.Z.Near x (3*((L:ℝ)^40)⁻¹))
    (bound : (P.dom^((2*w+L)*w+L)).card < 2^w*T.card)
    (bad : ¬V.Detect z) :
    ∃ X Y, V.Return T X Y z := by
  classical
  let B := (P.dom^z).filter (fun g => V.Z.Near g (1/100))
  have inc : B ⊆ P.dom^z := filter_subset _ _
  have near : ∀ x ∈ B, V.Z.Near x (1/100) := fun _ hx => (mem_filter.mp hx).2
  have room := V.room
  have seed := h.seed_len
  have a : Alphabet B := by
    refine ⟨mem_filter.mpr ⟨one_mem_pow W.unit,V.Z.near_mono V.Z.near_one (by norm_num)⟩,?_⟩
    intro x hx
    exact mem_filter.mpr ⟨inv_power W.inv (inc hx),
      V.Z.near_inv (V.O.pad (inc hx) (by omega)) (near _ hx)⟩
  have small : 3*((L:ℝ)^40)⁻¹ ≤ 1/100 := by
    have b := h.big_cast
    have p : 0 < (L:ℝ) := by linarith
    field_simp
    have r := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 40)
    nlinarith only [b,r]
  have keep : T ⊆ B := fun x hx =>
    mem_filter.mpr ⟨V.O.pad (sub hx) zp,V.Z.near_mono (rot _ hx) small⟩
  let X := spin P.dom B w
  have pad : spin P.dom T w ⊆ X := by
    intro x hx
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_spin.mp hx
    exact mem_spin.mpr ⟨y,hy,t,keep ht,rfl⟩
  have u := V.alpha
  have tower : Padded P.dom X T w (2*w+z) L (n+1) :=
    ⟨u,spin_alpha u a w,thick_normal u
      (inc.trans (pow_subset_pow_right W.unit (by omega))) keep bound,
      spin_sub u inc w,pad,by omega,h.length,bound⟩
  let Y := tier P.dom X w (n+1) ∪ spin P.dom T w
  refine ⟨X,Y,tower.norm,(spin_base u).trans pad,?_,tower.initial,
    join_alpha (tier_alpha u tower.x _ _) (spin_alpha u alphabet _),
    union_subset (tower.level le_rfl) (pad.trans tower.initial),?_,fun t => tower.lift t⟩
  · unfold Detect at bad
    push Not at bad
    obtain ⟨x,hx,m,ne⟩ := bad
    exact ⟨x,hx,spin_base u (show x ∈ B from mem_filter.mpr ⟨hx,m⟩),ne⟩
  intro y hy
  exact (mem_union.mp hy).elim (all_small h V u inc near y)
    (V.fine_conjugate sub disp rot (by omega) y)

end Frame

end BGT.Gap.Power.Ratio
