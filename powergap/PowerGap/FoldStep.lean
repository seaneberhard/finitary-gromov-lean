/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldScale

/-! The local estimate at a single power scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable [FiniteDimensional ℝ E]
variable {S : Finset (Rot E)} {J B H K N l₀ j R h : ℕ}
variable {F : Finset (E →L[ℝ] E)}

theorem local_step (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : 100 ≤ K) (ks : 1 ≤ k) (slots : 1+B*k ≤ m)
    (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kn : k ≤ n)
    (words : m^H ≤ n^6) (dyad : 4*n^(12*K) ≤ 2^j)
    (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (step : 2*(separationIndex H+1) ≤ n) (length : J ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : S ⊆ C^l₀)
    (len : (l₀+l₀)*m^H*(1+4^(2*(separationIndex H+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) <
      invPower n K ^ (separationIndex H+1+(separationIndex H+2)*(2*(separationIndex H+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Y ∈ F, ‖op U - Y‖ ≤ ε)
    (size : F.card ≤ N^J) (np : 1 ≤ N) (jp : 0 < J)
    (close : ∀ U ∈ S, ud U 1 ≤ invPower n K) (sep : UDSeparated S (invPower n (2*K))) :
    S.card ≤ N^(H*m)*2^(j*finrank ℝ E) := by
  have sch : Schedule n B H k m (level (n^(12*K))) (base (n^(12*K)))
      (fine (n^(12*K)) H) (fine (n^(12*K)) H) := by
    simpa only [Nat.cast_one, one_mul] using
      concrete_schedule big low ks slots width gain kn words (one_le_pow₀ (by omega : 1 ≤ n) (n:=6))
  have count : B^H ≤ n^6 :=
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right B ks).trans (by omega : B*k ≤ m)) H).trans words
  have ab : AbelCost E (invPower n (12*K)) (invPower n (2*K)) (2^(j*finrank ℝ E)) :=
    abel_cost_bound big dim (invPower_mono big (by omega : 4*(2*K)+31 ≤ 12*K))
      ((Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 2*K+3 ≤ 12*K)).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans dyad))
  exact cell sch dim (invPower_pos big K)
    ((invPower_tiny big (by omega : 1 ≤ K)).trans (by norm_num))
    (scale_thin big low dim) (scale_near big low words) close (by unfold base; positivity)
    enough (concrete_room big low count dyad) (scale_time big low step length)
    one sym letters len scale cover size np jp (record_resolution big low H) ab sep

end BGT.Gap.Power.Rotations.ShortProbes
