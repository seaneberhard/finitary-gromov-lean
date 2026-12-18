/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCharges
public import PowerGap.RatioSource

/-! Reading the translated vector and its drift from one average. A difference of two averages controls every translated jump without any pointwise union bound over the generating set. -/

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

open Wave
def Space (P : Law G) (N : ℕ) := P.dom^(16*N)

def Cost (P : Law G) (N : ℕ) (x : ι → ℝ) (t : ℝ)
    (f : G × G → ι → ℝ) : Prop :=
  (∑ i ∈ Space P N ×ˢ Space P N, Penalty (f i) x) ≤ (P.dom.card:ℝ)^2 * exp t

variable (W : Window P ι N)
def single (f : ι → ℝ) (i : G × G) := W.move i.1 f
def diff (f : ι → ℝ) (i : G × G) := W.move i.2 f - W.move i.1 f

include W in
theorem place (hx : x ∈ P.dom^(4*N)) (s) (hs : s ∈ P.dom) :
    x*s ∈ Space P N := by
  have b : x*s ∈ P.dom^(4*N+1) := by rw [pow_succ]; exact mem_mul.mpr ⟨x,hx,s,hs,rfl⟩
  exact pow_subset_pow_right W.unit (by have := W.pos; omega : 4*N+1 ≤ 16*N) b

theorem left_mean (supp : W.Supported N f) (hx : x ∈ P.dom^(4*N)) :
    P.meanVec (fun s => W.move (x*s) f) = W.move x (mean W.toMoves f) := by
  have a : P.meanVec (fun s => W.move (x*s) f) =
      P.meanVec (fun s => W.move x (W.move s f)) := by
    funext i
    refine P.congr ?_
    intro s hs
    dsimp only
    rw [W.compose supp hx (W.letter hs (by have := W.pos; omega))]
  rw [a]
  exact P.mean_mulVec (shift (W.act x)) (fun s => W.move s f)

theorem read (h : Overlap S r P) (p : 0 ≤ t)
    (supp : W.Supported N f) (hx : x ∈ P.dom^(4*N))
    (cap : Cost P N v t (single W f)) :
    |v ⬝ᵥ W.move x (mean W.toMoves f)| ≤ (t+1)*len f := by
  have a := h.read_pair (single W f) p (place (W := W) hx) (place (W := W) hx) v
    (fun _ _ _ _ => (W.move_len _ _).le) cap
  simp only [single,P.mean_const] at a
  rwa [left_mean W supp hx] at a

theorem differ (supp : W.Supported N f) (hx : x ∈ P.dom^(4*N))
    (hy : y ∈ P.dom) (small : ∀ a ∈ P.dom, len (W.jump f a) ≤ C)
    (s) (hs : s ∈ P.dom) (u) (hu : u ∈ P.dom) :
    len (diff W f (x*s,x*y*u)) ≤ 3*C := by
  have np := W.pos
  have z : y*u ∈ P.dom^(4*N) := mem_power_le W.unit (W.letter hy (le_refl 1))
    (W.letter hu (le_refl 1)) (by omega)
  rw [diff,mul_assoc,W.compose supp hx z,W.compose supp hx (W.letter hs (by omega))]
  have eq : W.move x (W.move (y*u) f) - W.move x (W.move s f) =
      W.move x (W.jump f (y*u)-W.jump f s) := by
    simp only [Moves.jump,Moves.move,mulVec_sub]
    abel
  rw [eq,W.move_len,W.jump_mul supp (W.letter hy (by omega)) (W.letter hu (by omega))]
  apply (len_sub _ _).trans
  refine (add_le_add (len_add _ _) le_rfl).trans ?_
  rw [W.move_len]
  linarith only [small _ hs,small _ hy,small _ hu]

theorem read_diff (h : Overlap S r P) (p : 0 ≤ t)
    (supp : W.Supported N f) (hsupp : W.Supported N (mean W.toMoves f))
    (hx : x ∈ P.dom^(4*N)) (hy : y ∈ P.dom) (hxy : x*y ∈ P.dom^(4*N))
    (small : ∀ a ∈ P.dom, len (W.jump f a) ≤ C) (cap : Cost P N v t (diff W f)) :
    |v ⬝ᵥ W.move x (W.jump (mean W.toMoves f) y)| ≤ (t+1)*(3*C) := by
  have a := h.read_pair (diff W f) p (place (W := W) hx) (place (W := W) hxy) v (differ W supp hx hy small) cap
  simp only [diff,P.mean_sub,P.mean_const] at a
  rw [left_mean W supp hxy,left_mean W supp hx,
    W.compose hsupp hx (W.letter hy (by have := W.pos; omega))] at a
  simpa only [Moves.jump,Moves.move,mulVec_sub] using a

end BGT.Gap.Power.Ratio
