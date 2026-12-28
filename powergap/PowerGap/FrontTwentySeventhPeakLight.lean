/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhExactBand

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Band dimension and the normalized trace of the exact restriction. -/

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

theorem size_band (Y : Rot E) (b : Set ℝ) :
    dR (bandSpace Y b) = ((bandSet (angleBand Y) b).card : ℝ) := by
  rw [dR,bandSpace,axis_rank]

theorem alive_band (v : b ∈ bandIds (angleBand Y)) : Nontrivial (bandSpace Y b) := by
  have s : 0 < (bandSet (angleBand Y) b).card := by
    obtain ⟨i,_,e⟩ := mem_image.mp v
    exact card_pos.mpr ⟨i,(band_point _ _ _).mpr e⟩
  have v : 0 < finrank ℝ (bandSpace Y b) := by rw [bandSpace,axis_rank]; exact s
  exact finrank_pos_iff.mp v

variable [Nontrivial E]

def bandSpin (Y : Rot E) (b : Set ℝ) : Rot (bandSpace Y b) :=
  Classical.choose (band_exact dR_pos Y b)

theorem band_moment (v : b ∈ bandIds (angleBand Y)) (n : ℕ) :
    realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      dR (bandSpace Y b) * tau (op ((bandSpin Y b)^n)) := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  rw [bandSpin,shadow_realTr (Classical.choose_spec (band_exact dR_pos Y b)),tau_eq,
    ← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! The diagonal entries of a band projection distinguish the band exactly. -/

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

theorem band_entry (Y : Rot E) (b : Set ℝ) (i : Fin (finrank ℝ E)) :
    cosWeight (angleBasis Y) (bandSpace Y b) i = if angleBand Y i = b then 1 else 0 := by
  unfold cosWeight bandSpace
  split
  · rename_i e
    subst b
    rw [starProjection_eq_self_iff.mpr (band_axis (angleBasis Y) (angleBand Y) i),
      real_inner_self_eq_norm_sq,(angleBasis Y).orthonormal.norm_eq_one,one_pow]
  · rename_i e
    rw [(starProjection_apply_eq_zero_iff _).mpr
      (band_orthogonal (angleBasis Y) (angleBand Y) e (band_axis _ _ i)),inner_zero_left]

theorem band_self_mass (Y : Rot E) (b : Set ℝ) :
    bandMass (angleBand Y) (cosWeight (angleBasis Y) (bandSpace Y b)) b =
      dR (bandSpace Y b) := by
  rw [size_band,bandMass]
  calc
    _ = ∑ _ ∈ bandSet (angleBand Y) b, (1:ℝ) := sum_congr rfl fun i hi => by
      rw [band_entry]
      simp only [(band_point _ _ _).mp hi,↓reduceIte]
    _ = _ := by simp

theorem band_trace_total (Y : Rot E) (n : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^n)) =
      realTr (op (Y^n)) := by
  have a := cos_weight_power (angle_diag Y) (⊤ : Submodule ℝ E) n
  rw [starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,one_mul] at a
  simp_rw [cos_weight_power (angle_diag Y),band_entry]
  rw [sum_comm,a]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  simp [band_mem,cosWeight,starProjection_top,(angleBasis Y).orthonormal.norm_eq_one]

end

/-! The rotation on each band has a large Fourier second moment. -/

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

variable [Nontrivial E]

theorem band_large (v : b ∈ bandIds (angleBand Y)) (p : 0 < k) (l : k ≤ finrank ℝ E) :
    (k:ℝ) ≤ 8*∑ n ∈ range k, tau (op ((bandSpin Y b)^n)) ^ 2 := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  have a : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u := band_square_trace (angle_diag Y) (bandSpace Y b) p (angle_band_near a l)
  have f := single_le_sum (f := fun c => bandMass (angleBand Y)
    (cosWeight (angleBasis Y) (bandSpace Y b)) c ^ 2) (fun _ _ => sq_nonneg _) v
  rw [band_self_mass] at f
  have z := (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k)).trans u
  simp_rw [band_moment v,mul_pow] at z
  rw [← mul_sum] at z
  apply le_of_mul_le_mul_left _ (pow_pos (dR_pos (E := bandSpace Y b)) 2)
  linarith only [z]

end

/-! The ambient wave is the dimension-weighted average of its band waves. -/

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
theorem wave_sum (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    wave N m ρ Y i = 1+∑ n ∈ range m, tau (op (Y^(n+1)))*(radial N ρ i ^ (n+1)).re := by
  simp [wave,signal_form,Complex.re_sum,coeff]

variable [Nontrivial E]

theorem band_average (Y : Rot E) (N m : ℕ) (ρ : ℝ) (i : ℕ) :
    ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i =
      dR E*wave N m ρ Y i := by
  have f : ∑ b ∈ bandIds (angleBand Y), dR (bandSpace Y b) = dR E := by
    simp only [size_band,band_card_sum,Fintype.card_fin]
    rfl
  simp_rw [wave_sum,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,f,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  congr 1
  calc
    _ = ∑ b ∈ bandIds (angleBand Y), realTr ((bandSpace Y b).starProjection*op (Y^(n+1))) :=
      sum_congr rfl (fun _ v => (band_moment v _).symm)
    _ = _ := by rw [band_trace_total,tau_eq,← mul_assoc,mul_inv_cancel₀ dR_pos.ne',one_mul]

end

/-! Estimate each heavy band by its mass in the peaks. -/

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

variable [Nontrivial E]

theorem band_nonnegative (s : WaveGrid N m h k ρ) (i : ℕ)
    (v : b ∈ bandIds (angleBand Y)) :
    0 ≤ dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  exact mul_nonneg dR_pos.le (wave_bounds s _ i).1

theorem band_focus (s : WaveGrid N m h k ρ) (l : k ≤ finrank ℝ E)
    (v : b ∈ bandIds (angleBand Y)) (p : 256*dR E ≤ k*dR (bandSpace Y b)) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ (bandSpin Y b) i := by
  have : Nontrivial (bandSpace Y b) := alive_band v
  apply wave_focus s _ _ (band_large v s.pos l)
  intro i _ good
  have u := (single_le_sum (fun _ w => band_nonnegative s i w) v).trans_eq
    (band_average Y N m ρ i)
  apply le_of_mul_le_mul_left _ (dR_pos (E := bandSpace Y b))
  linarith only [u,mul_le_mul_of_nonneg_left good (dR_pos (E := E)).le,p]

end

/-! Sum the heavy band estimate without losing a factor for the number of bands. -/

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

variable [Nontrivial E] {r : ℕ}

theorem peak_mass (s : WaveGrid N m h k ρ) (Y : Rot E) (l : k ≤ finrank ℝ E)
    (p : 256*dR E ≤ (k:ℝ)*r) :
    (N:ℝ)*k*(bandLoss (angleBand Y) r).card ≤
      256*m*(dR E * ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i) := by
  have a (b : Set ℝ) (v : b ∈ bandIds (angleBand Y)) :
      (N:ℝ)*k*(if r < (bandSet (angleBand Y) b).card then
        ((bandSet (angleBand Y) b).card:ℝ) else 0) ≤
        256*m*∑ i ∈ peaks N m ρ Y, dR (bandSpace Y b)*wave N m ρ (bandSpin Y b) i := by
    split
    · rename_i u
      have g : (r:ℝ) ≤ dR (bandSpace Y b) := by rw [size_band];exact_mod_cast u.le
      have o := band_focus s l v (p.trans (mul_le_mul_of_nonneg_left g (by positivity)))
      rw [← mul_sum,← size_band]
      have : Nontrivial (bandSpace Y b) := alive_band v
      linarith only [mul_le_mul_of_nonneg_right o (dR_pos (E := bandSpace Y b)).le]
    rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => band_nonnegative s i v)
  have u := sum_le_sum a
  rw [← mul_sum,← band_loss_sum,← mul_sum,sum_comm (s := bandIds (angleBand Y))] at u
  simp_rw [band_average] at u
  rwa [← mul_sum] at u

end

/-! Numerical cost of the exceptional set on the radial grid. -/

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

theorem wave_room (p : k ≤ t) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p)

theorem grid_fees (p : 20 ≤ t) (a : 0 ≤ c) (b : (t:ℝ)^20*c ≤ N) :
    (t:ℝ)^10*((2*(↑(t^2:ℕ):ℝ)+2)*c+N*(1/2)^(t^2)) ≤ N := by
  have q : (20:ℝ) ≤ t := by exact_mod_cast p
  have w : (1:ℝ) ≤ t := by linarith only [q]
  have u : (t:ℝ)^20 ≤ 2^(t^2) := by exact_mod_cast wave_room p
  have z : (t:ℝ)^20*(1/2)^(t^2) ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr u
  have e : 2*(t:ℝ)^10*(2*(t:ℝ)^2+2) ≤ (t:ℝ)^20 := by
    have f : 8*(t:ℝ)^12 ≤ (t:ℝ)^20 := by
      rw [show 20 = 8+12 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) q).trans
        (le_self_pow₀ w (by decide))) (by positivity)
    linarith only [f,pow_le_pow_right₀ w (by decide : 10 ≤ 12)]
  have i : 2*(t:ℝ)^10 ≤ (t:ℝ)^20 := by
    linarith only [e,pow_nonneg (by positivity : (0:ℝ) ≤ t) 12,
      pow_nonneg (by positivity : (0:ℝ) ≤ t) 10]
  have l := (mul_le_mul_of_nonneg_right i (show (0:ℝ) ≤ (1/2)^(t^2) by positivity)).trans z
  rw [Nat.cast_pow]
  linarith only [(mul_le_mul_of_nonneg_right e a).trans b,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) N)]

end

/-! A small total radial cost excludes a large union of heavy bands. -/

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

theorem low_loss {x d : ℝ} (s : ProbeSpace t) (p : 0 < N) (q : 0 < k)
    (md : m = k*t^3) (dp : 0 ≤ d) (cp : 0 ≤ c)
    (a : (t:ℝ)^10*c ≤ N) (b : (N:ℝ)*k*x ≤ 256*m*(d*c)) :
    x ≤ 1/10^24*d := by
  have h : 256*(10:ℝ)^24 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 256*10^24 ≤ t)
  have l : 256*(10:ℝ)^24*(t:ℝ)^3 ≤ (t:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h]) (by decide)
  have z := (mul_le_mul_of_nonneg_right l cp).trans a
  rw [md,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N*(k:ℝ) by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (show 0 ≤ (k:ℝ)*d by positivity)]

theorem WaveGrid.light [Nontrivial E] {d : ℕ} (s : ProbeSpace t)
    (w : WaveGrid N m (t^2) (t^d) ρ) (md : m = t^d*t^3) (Y : Rot E)
    (l : t^d ≤ finrank ℝ E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c) (room : (t:ℝ)^20*c ≤ N)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    LightAt Y t d := by
  intro n _ hi
  have a : 256 ≤ t^10000 := (le_trans (by decide) s.large).trans (Nat.le_self_pow (by decide) _)
  have b : 256*dR E ≤ (↑(t^d:ℕ):ℝ)*n := by
    unfold dR
    exact_mod_cast (Nat.mul_comm 256 _ ▸ (Nat.mul_le_mul_left (finrank ℝ E) a).trans hi :
      256*finrank ℝ E ≤ t^d*n)
  have cp : 0 ≤ c := (sum_nonneg (fun i h => (g i h).1)).trans fee
  have z := grid_fees (le_trans (by decide) s.large) cp room
  exact low_loss s w.size w.pos md dR_pos.le
    (sum_nonneg fun i _ => (wave_bounds w Y i).1)
    ((mul_le_mul_of_nonneg_left (w.fees Y A fee g) (by positivity)).trans z)
    (peak_mass w Y l b)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
