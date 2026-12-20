/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioThrough

/-! The two geometric alternatives with numerical hypotheses displayed separately. The fine net is spent only on normal generation and on bounding the image. The coarse net is charged to the greater restart radius. -/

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

variable {R R' i f g : ℕ} {budget α η μ : ℝ}

include V in
theorem alternative (h : Overlap S r P) (top : gen S = ⊤)
    (tower : TowerRoom L w z n) (zp : 2 ≤ z)
    (cap : (S^R).card < 2^i*S.card) (volume : mass S R ≤ budget)
    (ctrl : 1 ≤ C)
    (fine : 4*C+((L:ℝ)^40)⁻¹ ≤ 2^f*((L:ℝ)^40)⁻¹)
    (pc : i+(f*d+f*d^2) ≤ w)
    (spin : r*((2*w+L)*w+L) ≤ R)
    (tp : 0 < t) (coarse : 4*C+t ≤ 2^g*t)
    (dense : ((g*d:ℕ):ℝ)*log 2 ≤ η*budget)
    (tiny : t+2*((L:ℝ)^24)⁻¹ ≤ μ) (small : ((L:ℝ)^22)⁻¹ ≤ μ)
    (room : r*(2*N) ≤ R/2)
    (radius : ((r*z:ℕ):ℝ) ≤ √R/2)
    (vol : budget + w*log 2 ≤ √R/4)
    (inc : 1 ≤ a) (pay : 1+η ≤ a^α)
    (long : 4*exp (a*log R) ≤ R') (cost : 2*((2*R'+1:ℕ):ℝ)*μ*δ < 1)
    (jb : 64 ≤ J) (jl : J ≤ L) (len : 2*J^5021*J+2*J^5021*J ≤ z)
    (rank : 4*d ≤ 2000000000*k) :
    Through S R α budget ∨ Realized (S^(2*J^5021)).card J (2000000000*k) := by
  have seed := tower.seed_len
  by_cases test : V.Detect z
  · exact Or.inr (V.realize test h.sub jb jl (by omega) len rank)
  left
  have lp : 0 < L := by omega
  obtain ⟨T,letter,sub,sz,disp,rot⟩ := V.fine (by positivity) fine
    (by linarith only [fine,ctrl])
  have bound := log_dense_power h sz cap pc
  have one : 1 ≤ (L:ℝ) := by exact_mod_cast lp
  have comp {i j : ℕ} (l : i ≤ j) : ((L:ℝ)^j)⁻¹ ≤ ((L:ℝ)^i)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one l)
  obtain ⟨X,Y,v⟩ := V.kernel tower zp letter sub
    (fun x hx => (disp x hx).trans (by linarith only [comp (by decide : 24 ≤ 40)]))
    (fun x hx => V.Z.near_mono (rot x hx)
      (by linarith only [comp (by decide : 40 ≤ 1600)]))
    ((card_le_card (power_sub h spin)).trans_lt bound) test
  obtain ⟨E,e,u,jump,close⟩ := V.wide tp coarse
  have price := (log_dense h.letters e ((card_le_card h.sub).trans jump)).trans
    (add_le_add_right dense _)
  exact V.through h top v letter (by omega) (by omega) bound e u price
    (fun x hx => (close x hx).trans tiny) small room radius
    ((add_le_add_left volume _).trans vol) inc pay long cost

end Frame

end BGT.Gap.Power.Ratio
