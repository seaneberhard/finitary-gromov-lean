/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldAdjoint

/-! Explicit parameters for rejecting a false positive in the commutation test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

variable {n d t : ℕ}

theorem power_fraction (big : 4096 ≤ t) (h : 32*n^3 ≤ 2^k) (dm : d ≤ n)
    (mn : m ≤ n) (nt : n ≤ t) :
    allowance (d^2) m (t^4) (t^8) k (2*((t:ℝ)^24)⁻¹) ≤ 1/4 := by
  have nd : (d:ℝ) ≤ n := by exact_mod_cast dm
  have nm : (m:ℝ) ≤ n := by exact_mod_cast mn
  have dt := nd.trans (Nat.cast_le.mpr nt : (n:ℝ) ≤ t)
  have mt := nm.trans (Nat.cast_le.mpr nt : (n:ℝ) ≤ t)
  have lo : (4096:ℝ) ≤ t := by exact_mod_cast big
  have tp : (0:ℝ) < t := by linarith
  have t1 : (1:ℝ) ≤ t := by linarith
  have hh : 32*(n:ℝ)^3 ≤ 2^k := by exact_mod_cast h
  unfold allowance loss
  push_cast
  have a : (1/2:ℝ)^k * (m*(4*(d:ℝ)^2)) ≤ 1/8 := by
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^k)]
    have b : (m:ℝ)*(4*(d:ℝ)^2) ≤ n*(4*(n:ℝ)^2) := by gcongr
    linarith only [hh,b]
  have b : (m:ℝ)*((30*(t:ℝ)^4*(t:ℝ)^8*(m*(2*((t:ℝ)^24)⁻¹)) +
      8*(t:ℝ)^4/(t:ℝ)^8)*(d:ℝ)^2) ≤ 1/16 := by
    calc
      _ ≤ (t:ℝ)*((30*(t:ℝ)^4*(t:ℝ)^8*(t*(2*((t:ℝ)^24)⁻¹)) +
          8*(t:ℝ)^4/(t:ℝ)^8)*(t:ℝ)^2) := by gcongr
      _ = 60/(t:ℝ)^8 + 8/(t:ℝ) := by field_simp; ring
      _ ≤ 60/(t:ℝ) + 8/(t:ℝ) := by
        apply add_le_add_left
        exact div_le_div_of_nonneg_left (by norm_num) tp (le_self_pow₀ t1 (by norm_num))
      _ ≤ 1/16 := by rw [← add_div,div_le_iff₀ tp]; linarith only [lo]
  linarith only [a,b]

theorem precision_bound (big : 4096 ≤ t) (d1 : d ≤ t) (m1 : m ≤ t) (k1 : k ≤ t) :
    precision d m (t^4) (t^8) k ((t:ℝ)^24)⁻¹ ((t:ℝ)^24)⁻¹ ≤ ((t:ℝ)^2)⁻¹ := by
  have lo : (4096:ℝ) ≤ t := by exact_mod_cast big
  have tp : (0:ℝ) < t := by linarith
  have t1 : (1:ℝ) ≤ t := by linarith
  have ds : √(d:ℝ) ≤ (t:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨tp.le, (Nat.cast_le.mpr d1).trans (le_self_pow₀ t1 (by norm_num))⟩
  unfold precision
  push_cast
  calc
    _ ≤ (4/(t:ℝ)^4 + 8*(t:ℝ)*(t:ℝ)^8*(t*(2*((t:ℝ)^24)⁻¹)+
        2*((t:ℝ)^24)⁻¹))*(t:ℝ) := by gcongr
    _ = 4/(t:ℝ)^3 + 16/(t:ℝ)^13 + 16/(t:ℝ)^14 := by field_simp; ring
    _ ≤ 4/(t:ℝ)^3 + 16/(t:ℝ)^3 + 16/(t:ℝ)^3 := by
      gcongr <;> norm_num
    _ ≤ _ := by field_simp; linarith only [lo]

variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)]

/-- A logarithmic number of subproduct probes suffice, even when the
required precision is much smaller than every inverse power of n. -/
theorem compress {C : Finset (Rot E)}
    (big : 4096 ≤ t) (nt : n ≤ t) (dim : finrank ℝ E ≤ n) (mn : C.card ≤ n)
    (it : 32*n^3 ≤ 2^k) (kt : k ≤ t) (one : 1 ∈ C)
    (small : ∀ Y ∈ C, ∀ Z ∈ C, ce Y Z ≤ ((t:ℝ)^24)⁻¹) :
    ∃ P ⊆ C^C.card, P.card ≤ k ∧ Detects P C ((t:ℝ)^24)⁻¹ ((t:ℝ)^2)⁻¹ := by
  have t0 : 0 < t := by omega
  exact detects (pow_pos t0 4) (pow_pos t0 8) one (by positivity) small
    (power_fraction big it dim mn nt) (precision_bound big (dim.trans nt) (mn.trans nt) kt)

end BGT.Gap.Power.Rotations.ShortProbes
