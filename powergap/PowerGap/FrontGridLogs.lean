/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPriceChoice

/-! A sufficiently large scale pays every fixed power of a logarithm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


open Filter
theorem poly_log_cutoff (r : ℕ) :
    ∃ C : ℕ, ∀ t ≥ C, 10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^r ≤ t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  refine ⟨2^(max v (10^160)),?_⟩
  intro t ht
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) tp.ne').mpr ht
  obtain ⟨a,b⟩ := max_le_iff.mp lg
  refine ⟨b,le_trans ?_ (Nat.pow_log_le_self 2 tp.ne')⟩
  have v₁ : ((Nat.log 2 t:ℕ):ℝ)^r / 2^(Nat.log 2 t) < 1 := hv _ a
  rw [div_lt_one (by positivity)] at v₁
  exact_mod_cast v₁.le

def ProbeSpace (t : ℕ) : Prop :=
  10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^(3*(2*10^49)) ≤ t

theorem probe_cutoff : ∃ C : ℕ, ∀ t ≥ C, ProbeSpace t :=
  poly_log_cutoff (3*(2*10^49))

end Front
end BGT.Gap.Power.Rotations
