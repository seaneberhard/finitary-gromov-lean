/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldFreeze

/-! Direct sums, including a frozen part with bounded relative motion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B w y u g Base W₀ : ℕ} {centers : Finset (E →L[ℝ] E)}

set_option maxHeartbeats 800000 in
theorem direct_sum (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ 2^t)
    (dim : finrank ℝ E ≤ n)
    (ks : 1 ≤ q) (slots : 1+B*q ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^q)
    (kn : q ≤ n) (words : m^g ≤ n^6) (enough : (t^3*2^h+3)*(finrank ℝ E)^2 < B^g)
    (steps : 2*(separationIndex g+1) ≤ t) (wp : 1 ≤ w) (wn : 2^h*w ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (cover : ∀ U ∈ C^(firstLength t*((l+l)*2^(t^16*(2^h*w)))), ∃ Z ∈ centers,
      ‖op U - Z‖ ≤ ((2:ℝ)^(t^16*(2^h*w)))⁻¹)
    (size : centers.card ≤ 2^(y*(2^h*w))) (rad : 2*invPower n (100*2^h) ≤ ε)
    (clock : 2^u = t^10) (fits : (t^12+3)*(finrank ℝ E)^2 < B^g)
    (fine : k+t^7 ≤ 2^(t^2)) (cells : cellCost (finrank ℝ E) t y g m h ≤ Base)
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 300))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp₀ : 0 < W₀) (len : W₀^r ≤ l) (endpt : (n^60)^3 < (v/2)^r*Base)
    (products : wordRate t^z*p*c.card ≤ W₀) (reach : 2*wordRate t^z ≤ W₀)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*moveCost (finrank ℝ E) t y g m u ≤ Base)
    (faithful : ∀ U ∈ H, Motion P (b ∪ c) U (((2:ℝ)^k)⁻¹) → ud U 1 ≤ ((2:ℝ)^k)⁻¹)
    (precision : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    {k₀ : ℕ} (startFine : k₀+t^7 ≤ 2^(t^2))
    (startSlack : (l:ℝ)*((2:ℝ)^k₀)⁻¹ ≤ 1/2000)
    (tight : ∀ U ∈ S, ∀ V ∈ S, Motion P b (U⁻¹*V) (1/4))
    (payoff : (boundDim*(2*v^R)*c.card+moveCost (finrank ℝ E) t y g m u)*cardRate t^z < Base) :
    S.card < 2^(Base*t^4+moveCost (finrank ℝ E) t y g m u) := by
  by_cases ne : S.Nonempty
  · have pl : 1 ≤ 2^h*w := wp.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have lp : 0 < l := (pow_pos wp₀ _).trans_le len
    have e : (1+1)*2^(t^16*(2^h*w)) ≤ firstLength t*((l+l)*2^(t^16*(2^h*w))) := by
      have u : 0 < firstLength t := by unfold firstLength; positivity
      exact (Nat.mul_le_mul_right _ (by omega : 1+1 ≤ l+l)).trans (Nat.le_mul_of_pos_left _ u)
    obtain ⟨T,d,t₁,t₂⟩ := freeze act sub big lo hi dim startFine ks slots width gain kn
      words fits steps clock pl wn sym (fun U a => cover U (pow_subset_pow_right one e a))
      size ne inside sep tight
    have a : T ⊆ C^(firstLength t) := d.trans (filter_subset _ _)
    have tH : ∀ U ∈ T, U ∈ H := fun U u => closed_word sub (a u)
    have hold : ∀ X ∈ (symmetric T)^l, Motion P b X (1/2000) := by
      intro X x
      exact (act.word (sym_in tH) (sym_small act tH (by positivity : 0 ≤ ((2:ℝ)^k₀)⁻¹)
        (fun _ j => (mem_filter.mp (d j)).2)) x).mono startSlack
    have u : T ⊆ symmetric T :=
      fun _ x => mem_insert_of_mem (mem_union_left _ x)
    have low := direct_quiet act (sym_in tH) big lo hi dim ks slots width gain kn
      words enough steps wp wn (mem_insert_self _ _) (symmetric_inverse _)
      (fun U a' => cover U (word_charge (sym_subset one sym a) a')) size rad clock fits fine cells
      u t₁ norm pos non room wp₀ len endpt products reach slack small allow ind dims prec pr start
      first vg wage rich faithful precision hold payoff
    have tp : 0 < t := by omega
    rw [pow_add,pow_mul (2:ℕ) Base]
    exact t₂.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left low (by positivity : t^4 ≠ 0)) (by positivity))
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  positivity

end ShortProbes
end BGT.Gap.Power.Rotations
