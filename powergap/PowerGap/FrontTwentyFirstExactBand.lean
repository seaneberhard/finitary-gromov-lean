/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFirstSquareEnd
public import PowerGap.DiscReturnRadius

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentyFirst

/-! The only outstanding assertion in this part is spectral spread with a projected trace. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldData.spread_remaining [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : divisorBase ≤ t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1195220 4195244) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 26980050)) Q P μ A C ∧
      ¬ SpreadStep (relatives s B) T J P t n (reachField η (tower t 26980050)) := by
  obtain ⟨T,Q,law,n,P,μ,A,C,m,v,h⟩ := z.remaining g base old a cp b
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,fun f => h ⟨m.square z g v.1.pos,f⟩⟩

end

/-! The nonnegative harmonic mass on the truncated radial grid. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

structure WaveGrid (N m h k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ m
  low : 0 ≤ ρ
  high : ρ ≤ 1
  mid : 1/2 ≤ ρ^k
  quiet : Disc.Quiet N m h ρ (45*N)

def radial (N : ℕ) (ρ : ℝ) (i : ℕ) : ℂ := ρ*phase N i

def wave (N m : ℕ) (ρ : ℝ) (Y : Rot E) (i : ℕ) : ℝ :=
  1+(signal m Y (radial N ρ i)).re

theorem WaveGrid.size (s : WaveGrid N m h k ρ) : 0 < N := by
  have := s.quiet.extra
  omega

theorem WaveGrid.unit (s : WaveGrid N m h k ρ) (i : ℕ) : ‖radial N ρ i‖ = ρ := by
  rw [radial,norm_mul,phase_norm s.size,mul_one,Complex.norm_real,Real.norm_of_nonneg s.low]

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.total (s : WaveGrid N m h k ρ) (Y : Rot E) :
    ∑ i ∈ range N, wave N m ρ Y i = N := by
  have r := s.quiet.extra
  have l := congrArg Complex.re (return_cancel (h := 0) Y ρ (by simpa using
    (show m < N by omega) : (0+1)*m < N))
  simp only [pow_zero,mul_one,Complex.re_sum,Complex.zero_re] at l
  simp only [wave,radial,sum_add_distrib,l,sum_const,card_range,nsmul_eq_mul,mul_one,add_zero]

theorem signal_short (Y : Rot E) (m : ℕ) (a : ‖z‖ ≤ 1) : ‖signal m Y z‖ ≤ m := by
  have f := signal_trim Y (Nat.zero_le m) a
  simpa [signal_form] using f

theorem wave_bounds [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ) :
    0 ≤ wave N m ρ Y i ∧ wave N m ρ Y i ≤ 2*m := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  have b : ‖signal m Y z‖ ≤ m := signal_short _ _ a
  have n : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have p : (1:ℝ) ≤ m := by exact_mod_cast s.quiet.pos
  have l := real_half (b.trans (by linarith only [p,n] : (m:ℝ) ≤ 45*N))
    (mul_nonneg (by positivity) (pow_nonneg s.low _)) s.quiet.tiny
    (jump_unit Y s.quiet.pos u) e
  change 0 ≤ 1+(signal m Y z).re ∧ 1+(signal m Y z).re ≤ 2*m
  exact ⟨by linarith only [l], by linarith only [p,(Complex.re_le_norm _).trans b]⟩

end

/-! On costly directions, subtract the oscillatory term before summing. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

theorem wave_step (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1/4) (h : ℕ)
    (v₀ : 0 ≤ 1+z.re) (p : 0 ≤ c) (good : c ≤ 1 → ‖z‖ ≤ 1/36) :
    (if 2 < 1+z.re then 1+z.re else 0) ≤ (z*w^h).re+(2*h+2)*c+(1/2)^h := by
  rcases le_total c 1 with l|l
  · have a := good l
    have o : ¬ 2 < 1+z.re := by linarith only [(Complex.re_le_norm _).trans a]
    simp only [o,↓reduceIte]
    have m : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (jump_small a b e) _)
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans m)).1,
      show 0 ≤ (2*(h:ℝ)+2)*c by positivity]
  have y := (Complex.re_le_norm _).trans (jump_diff b (e.trans (by norm_num)) h)
  rw [Complex.sub_re] at y
  have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
  split
  · linarith only [y,v,show (0:ℝ) ≤ (1/2)^h by positivity]
  · linarith only [y,v,v₀,show (0:ℝ) ≤ (1/2)^h by positivity]

theorem wave_cost [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ)
    (p : 0 ≤ c) (g : c ≤ 1 → ‖signal N Y (radial N ρ i)‖ ≤ 1/40) :
    (if 2 < wave N m ρ Y i then wave N m ρ Y i else 0) ≤
      (signal m Y (radial N ρ i)*(jump m Y (radial N ρ i))^h).re+(2*h+2)*c+(1/2)^h := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  apply wave_step (jump_unit Y s.quiet.pos u) (e.trans s.quiet.acc) h (wave_bounds s Y i).1 p
  intro l
  have x := signal_trim Y (show m ≤ N by omega) a
  rw [show ‖z‖ = ρ from s.unit i] at x
  have y := norm_sub_norm_le (signal m Y z) (signal N Y z)
  rw [norm_sub_rev] at y
  have b : ‖signal N Y z‖ ≤ 1/40 := g l
  linarith only [x,y,s.quiet.trim,b]

end

/-! Linear mass bound on the directions of high density. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

def peaks (N m : ℕ) (ρ : ℝ) (Y : Rot E) :=
  (range N).filter (fun i => 2 < wave N m ρ Y i)

theorem WaveGrid.fees [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i ≤ (2*h+2)*c+N*(1/2)^h := by
  have a (i : ℕ) (hi : i ∈ range N) := wave_cost s Y i (g i hi).1 (g i hi).2
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel Y ρ s.quiet.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  simp only [radial] at y
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,j,zero_add] at y
  rw [peaks,sum_filter]
  exact y.trans (add_le_add_left (mul_le_mul_of_nonneg_left fee (by positivity)) _)

end

/-! Plancherel lower bound including the constant coefficient. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.energy (s : WaveGrid N m h k ρ) (Y : Rot E) :
    2*∑ i ∈ range N, wave N m ρ Y i ^ 2 =
      2*N+(N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2 := by
  have r := s.quiet.extra
  have a := real_sum Y ρ r
  rw [trim_energy Y (by omega : m ≤ N)] at a
  have b := s.total Y
  simp only [wave,radial,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have u (x : ℝ) : (1+x)^2 = 1+2*x+x^2 := by ring
  simp only [wave,radial,u,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [a,b]

theorem WaveGrid.large (s : WaveGrid N m h k ρ) (Y : Rot E)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (Y^i))^2) :
    (N:ℝ)*k ≤ 64*∑ i ∈ range N, wave N m ρ Y i ^ 2 := by
  have a (i : ℕ) (hi : i ∈ range k) :
      (1/2:ℝ)^2 * coeff Y i ^ 2 ≤ (ρ^(i+1)*coeff Y i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (s.mid.trans (pow_le_pow_of_le_one s.low s.high (mem_range.mp hi))) 2) (sq_nonneg _)
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono s.le) (fun _ _ _ => sq_nonneg _))
  rw [← mul_sum] at b
  have t : |tau (op (Y^0))| ≤ 1 := (tau_bound _).trans (norm_op _)
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,one_pow] at u
  have f := big.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ k)) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 8))
  rw [sum_range_succ'] at f
  change (k:ℝ) ≤ 8*((∑ i ∈ range k, coeff Y i ^ 2)+tau (op (Y^0))^2) at f
  have v : (k:ℝ) ≤ 32*(2+∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2) := by
    linarith only [f,b,u]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) N),s.energy Y]

end

/-! A band with concentrated powers must put mass at the peaks of the ambient wave. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem wave_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (s : WaveGrid N m h k ρ) (Y : Rot E) (V : Rot F)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (V^i))^2)
    (good : ∀ i ∈ range N, wave N m ρ Y i ≤ 2 → 128*wave N m ρ V i ≤ k) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ V i := by
  have a (i : ℕ) (hi : i ∈ range N) :
      128*wave N m ρ V i ^ 2 ≤ k*wave N m ρ V i+
        256*m*(if 2 < wave N m ρ Y i then wave N m ρ V i else 0) := by
    obtain ⟨p,q⟩ := wave_bounds s V i
    split
    · linarith only [mul_le_mul_of_nonneg_right q p,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p]
    · rename_i u
      linarith only [mul_le_mul_of_nonneg_right (good i hi (le_of_not_gt u)) p]
  have l := sum_le_sum a
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s.total V] at l
  rw [peaks,sum_filter]
  linarith only [l,s.large V big]

end

/-! Exact restriction to one invariant angle band. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadow_zero {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) (v : P) :
    (Y^i) v = (↑((V^i) v) : E) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have a := x v
    rw [zero_mul] at a
    replace a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
    rw [pow_succ,pow_succ]
    change (Y^i) (Y (P.subtypeₗᵢ v)) = _
    rw [a]
    exact ih (V v)

theorem shadow_realTr {V : Rot P} (x : Shadows P.subtypeₗᵢ Y V 0) (i : ℕ) :
    realTr (P.starProjection*op (Y^i)) = realTr (op (V^i)) := by
  let L := P.orthogonalProjectionOnto.comp (op (Y^i))
  have w : L.comp P.subtypeL = op (V^i) := by
    ext v
    change (P.orthogonalProjectionOnto ((Y^i) v) : E) = (↑((V^i) v) : E)
    rw [shadow_zero x i]
    exact starProjection_eq_self_iff.mpr ((V^i) v).prop
  exact (realTr_rect P.subtypeL L).trans (congrArg realTr w)

theorem band_exact (p : 0 < dR E) (Y : Rot E) (b : Set ℝ) :
    ∃ V : Rot (bandSpace Y b), Shadows (bandSpace Y b).subtypeₗᵢ Y V 0 := by
  have a := band_comm p (X := Y) (Y := Y) (δ := 0) (by simp [commError]) b
  rw [mul_zero] at a
  simpa only [mul_zero] using band_correct a (by norm_num)

end

end TwentyFirst
end Front
end BGT.Gap.Power.Rotations
