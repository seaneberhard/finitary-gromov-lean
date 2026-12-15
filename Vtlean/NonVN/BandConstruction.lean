import Vtlean.NonVN.TraceGap

/-!
# Constructing a spectral band from a vector of small drift
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {C x V : ℝ} {k : ℕ}

theorem spectral_loss {C u r d L y : ℝ} (hC : 1200001 ≤ C)
    (hu : 0 < u) (hr : 0 ≤ r) (hd : 1 ≤ d) (hL : 1/(10000*d) ≤ L)
    (hy : 0 ≤ y) (h : u^2*L^2*y^2 ≤ 32*r) : y ≤ C*√r*d^2/u := by
  have hd' : 0 < d := by linarith
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hm : u*L*y ≤ 6*√r := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hr]
    linarith
  rw [le_div_iff₀ hu]
  apply le_of_mul_le_mul_left _ hL'
  rw [div_le_iff₀ (by positivity)] at hL
  have hh : 6 ≤ C*d^2*L := by
    calc
      _ ≤ 1200001*d^1*L := by rw [pow_one]; linarith
      _ ≤ _ := by gcongr; norm_num
  linarith only [hm,mul_le_mul_of_nonneg_right hh (sqrt_nonneg r)]

theorem band_of_small_drift (h : Marking S) (hr : Regime C x V k)
    (hv : volume S (exp x) ≤ V) (hs : (S.card:ℝ) ≤ 10*V)
    (a : Rotation G E) (v : E) (he : avg S (fun s => ‖a.delta v s‖^2) = 1)
    (hu : ‖v-a.step S v‖^2 ≤ exp (-(7/10)*x)) :
    ∃ (j : Fin k) (p : Compression G (E →L[ℝ] E)) (L : ℝ),
      FiniteDimensional ℝ p.space ∧ (p.rank:ℝ) ≤ C*(V/x) ∧
      p.Band S v (scale x j) (factor x k) L
        (C*√(S.card:ℝ)*(V/x)^2/(scale x j*factor x k^4)) := by
  obtain ⟨j,q,hq⟩ := a.stable_time h hr hv hs v he hu
  have htime := hr.times j
  have hρ := htime.pos
  have hF := htime.F_pos
  have hC := hr.cpos
  have hd : 0 < V/x := by linarith [hr.d1]
  have hL : 0 < level q := lt_of_lt_of_le (by positivity) hq.lower
  obtain ⟨d⟩ := hq.finite.block hL
  have hf : 1/factor x k ≤ level q :=
    (one_div_le_one_div_of_le (by positivity) (by linarith [hr.control] :
      10000*(V/x) ≤ factor x k)).trans hq.lower
  obtain ⟨hcap,hleak⟩ := d.capture_leak a h v he hq.finite hq.big hq.residual
  refine ⟨j,d.projection a,level q,?_,?_,?_,hf,hr.size hs,he,?_,by positivity,?_,
    hr.leak_small j hs hf,hq.error,hq.cap⟩
  · rw [d.space]
    exact d.dim
  · rw [d.rank]
    have hm := d.mass.trans (hq.finite.trace d.ortho d.I)
    have hx := mul_le_mul_of_nonneg_left hq.lower (Nat.cast_nonneg (α:=ℝ) d.I.card)
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hx
    have hh : (d.I.card:ℝ) ≤ 20000*(V/x) := by
      linarith [mul_le_mul_of_nonneg_right hm hd.le]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [hr.c_big]) hd.le)
  · rw [d.rank]
    exact_mod_cast Finset.card_pos.mpr d.ne
  · rw [d.rank]
    exact hcap
  · intro s hs'
    exact spectral_loss hr.c_big (by positivity) (Nat.cast_nonneg _) hr.d1 hq.lower
      (norm_nonneg _) (hleak s hs')

/-- A genuine vector in a real Hilbert space, for a local volume bound.
No smooth spectral projection or entropy statement is in the input. -/
def SmallDrift (C : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (x V : ℝ) (k : ℕ),
    Marking S → Regime C x V k → volume S (exp x) ≤ V → (S.card : ℝ) ≤ 10*V →
    (¬ ∀ g, g ∈ ball S (exp (2/5*x))) →
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (a : Rotation G E) (v : E),
      avg S (fun s => ‖a.delta v s‖^2) = 1 ∧ ‖v-a.step S v‖^2 ≤ exp (-(7/10)*x)

theorem band_selection_of_small_drift (hd : SmallDrift.{u} C) : BandSelection.{u} C := by
  intro G _ S x V k h hr hv hs hn
  obtain ⟨E,_,_,_,a,v,he,hu⟩ := hd S x V k h hr hv hs hn
  obtain ⟨j,p,L,hf,hb,hp⟩ := band_of_small_drift h hr hv hs a v he hu
  exact ⟨j,E,inferInstance,inferInstance,inferInstance,p,v,L,hf,hb,hp⟩

end Vtlean.NonVN
