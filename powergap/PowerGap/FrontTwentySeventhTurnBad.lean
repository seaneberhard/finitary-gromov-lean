/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTiltFit

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! One common exceptional subspace permits iterated reductions of every small defect. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

structure Turning (t p q : ℕ) (D T : Finset (Rot E)) (C : Submodule ℝ E)
    (δ : ℝ) : Prop where
  budget : (q:ℝ)*δ ≤ (tower t 26268770)⁻¹
  inWords : T ⊆ D^(p^4)
  apart : UDSeparated T (1/20000)
  many : 2^(finrank ℝ E*t^27187900) < T.card
  quiet : ∀ X ∈ T, ∀ v ∈ C, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖
  free : ∀ Q : Submodule ℝ E, 2*finrank ℝ Q ≤ finrank ℝ E →
    Fixed D id Q.starProjection δ →
      ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*(tower t 26268770)⁻¹*‖v‖
  drop : ∀ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E →
    ∀ W : E →L[ℝ] E, ∃ U ∈ D^q,
      ‖vec (tilted P U * Cᗮ.starProjection * W)‖^2*t ≤ ‖vec W‖^2

theorem FieldData.turning (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800))) (stop : k+36 ≤ t) :
    ∃ q T C, Turning t p q (relatives u B) T C (clockAt t η k) := by
  obtain ⟨law,q,short,bound,fixed⟩ := z.orient (relatives u B) (by omega : k+4 ≤ t)
  obtain ⟨C,T,_,_,_,cap,sub,sep,card,h,e⟩ := z.words _ keep (k+5+1) (by omega)
  have m : clockAt t η k ≤ clockAt t η (k+5+1) := by
    rw [clock_add (k:=k) (l:=6)]
    exact le_mul_of_one_le_right (z.positive k).le (one_le_pow₀ (tower_one _ _))
  refine ⟨q,T,C,bound,sub,sep,card,h,
    fun Q rq fq => e Q rq (fun _ hh => (fq _ hh).trans m),?_⟩
  intro P rk W
  have cov := tilt_cov law (by positivity : (0:ℝ) < (finrank ℝ P:ℝ)+1)
    (by simp : (finrank ℝ P:ℝ) ≤ (finrank ℝ P:ℝ)+1)
  have tp : (0:ℝ) < t := by exact_mod_cast z.room.1
  have a := z.clock_slot (by omega : k+5+1 ≤ t) (z.rigid _ keep) cap cov
    (normalize_fix (fixed P))
  exact turn_pick (rel_one keep.2.1) short tp
    (fun x hx => mean_limit (by positivity) (tilt_fit z.big z.high rk) tp (a x hx)) W

end

/-! Combine quietness on the common subspace with one rotated record. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem quiet_pair (hx : ∀ v ∈ C, ‖X v-v‖ ≤ ε*‖v‖)
    (hy : ∀ v ∈ C, ‖Y v-v‖ ≤ ε*‖v‖) (p : 0 ≤ ε) :
    ‖(op X-op Y)*C.starProjection‖ ≤ 2*ε := by
  refine opNorm_le_bound _ (by positivity) (fun v => ?_)
  let w := C.starProjection v
  change ‖X w-Y w‖ ≤ _
  rw [← sub_sub_sub_cancel_right (X w) (Y w) w]
  have h := proj_mem C v
  exact (norm_sub_le _ _).trans ((add_le_add (hx w h) (hy w h)).trans (by
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.norm_starProjection_apply_le _) (by positivity)))

omit [DecidableEq (Rot E)] in
theorem end_record (r : ‖W-W*M‖ ≤ δ) (q : ‖W*C.starProjection‖ ≤ ε) :
    ‖W-W*(M*Cᗮ.starProjection)‖ ≤ δ+ε := by
  have e : W-W*(M*Cᗮ.starProjection) = (W-W*M)*Cᗮ.starProjection + W*C.starProjection := by
    rw [sub_mul,← mul_assoc,show Cᗮ.starProjection = 1-C.starProjection from
      C.starProjection_orthogonal, mul_sub W 1,mul_one]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Cᗮ.starProjection_norm_le).trans r)) q)

end

/-! Repeated rotated records leave a small common right factor. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

def Records (D : Finset (Rot E)) (q : ℕ) (P : Submodule ℝ E) (s : Finset I)
    (B : I → Rot E) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ V ∈ D^q, ∀ u ⊆ s, u.Nonempty →
    ∃ r, Shrink u r (2^l) ∧ ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (B x)-op (B y))-(op (B x)-op (B y))*tilted P V‖ ≤ ε

theorem Turning.repeat (h : Turning t p q D R C δ)
    (inc : ∀ x ∈ s, B x ∈ R) (ne : s.Nonempty)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (take : Records D q P s B l ε) (j : ℕ) :
    ∃ r, Shrink s r (2^(j*l)) ∧
      ∃ X : E →L[ℝ] E, ‖X‖ ≤ 1 ∧ ‖vec X‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ) ∧
      ∀ x ∈ r, ∀ y ∈ r, ‖(op (B x)-op (B y))-(op (B x)-op (B y))*X‖ ≤
        j*(ε+2*((p:ℝ)^6)⁻¹) := by
  induction j with
  | zero =>
    refine ⟨s,⟨Subset.rfl,ne,by simp⟩,1,opNorm_le_bound _ zero_le_one (fun x => by simp),
      by rw [vec_id_sq,pow_zero,mul_one],?_⟩
    intros
    simp
  | succ j ih =>
    obtain ⟨u,us,X,xp,xm,xe⟩ := ih
    obtain ⟨V,hV,y⟩ := h.drop P rk X
    obtain ⟨r,ru,re⟩ := take V hV u us.1 us.2.1
    have rs := us.trans ru
    refine ⟨r,by rw [Nat.succ_mul,pow_add]; exact rs,tilted P V*Cᗮ.starProjection*X,?_,?_,?_⟩
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) xp).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          Cᗮ.starProjection_norm_le).trans (tilted_bound _ _))))
    · rw [pow_succ' (t:ℝ) j,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right y (by positivity)).trans xm
    intro x hx w hw
    rw [Nat.cast_succ,add_mul,one_mul]
    exact turn_triangle xp (xe x (ru.1 hx) w (ru.1 hw)) (end_record (re x hx w hw)
      (quiet_pair (h.quiet _ (inc _ (rs.1 hx))) (h.quiet _ (inc _ (rs.1 hw))) (by positivity)))

end

/-! Numerics for a fixed number of rotations. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

theorem turn_small (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    4*(d:ℝ) ≤ (t:ℝ)^74000000 := by
  suffices 4*d ≤ t^74000000 by exact_mod_cast this
  have h := Nat.mul_le_mul (show 4 ≤ t by omega) dim
  rw [← pow_succ'] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem turn_fee_fit (big : 120000000 ≤ t) (fee : l ≤ d*t^27187899) :
    74000000*l ≤ d*t^27187900 := by
  have h := Nat.mul_le_mul (show 74000000 ≤ t by omega) fee
  rwa [mul_left_comm t,← pow_succ'] at h

theorem turn_close (big : 120000000 ≤ t) (m : (t:ℝ) ≤ p) :
    2*((↑(74000000:ℕ):ℝ)*(((t:ℝ)^2)⁻¹+2*((p:ℝ)^6)⁻¹)) ≤ 1/20000 := by
  have g : (120000000:ℝ) ≤ t := by exact_mod_cast big
  have tp : 0 < (t:ℝ) := by linarith
  have l : ((p:ℝ)^6)⁻¹ ≤ ((t:ℝ)^2)⁻¹ :=
    inv_anti₀ (by positivity) ((pow_le_pow_left₀ tp.le m 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  calc
    _ ≤ 2*((t:ℝ)*(((t:ℝ)^2)⁻¹+2*((t:ℝ)^2)⁻¹)) := by
      have h : (↑(74000000:ℕ):ℝ) ≤ t := by norm_num; linarith
      gcongr
    _ = 6/(t:ℝ) := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ tp]; linarith

end

/-! An inexpensive record for each rotation contradicts separation. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

omit [DecidableEq (Rot E)] in
theorem factor_close (tp : 0 < t)
    (size : 4*(finrank ℝ E:ℝ) ≤ (t:ℝ)^j)
    (drop : ‖vec M‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ))
    (rec : ‖W-W*M‖ ≤ ε) : ‖W‖ ≤ 2*ε := by
  have sm : ‖vec M‖^2 ≤ 1/4 := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (t:ℝ)^j)]
    linarith only [drop,size]
  have m : ‖M‖ ≤ 1/2 := (norm_lt_vec M).trans (by nlinarith only [sm])
  have h := (norm_mul_le W M).trans (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  linarith only [rec,h,norm_sub_norm_le W (W*M)]

theorem Turning.no_records (h : Turning t p q D R C δ)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000) (m : (t:ℝ) ≤ p)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (fee : l ≤ finrank ℝ E*t^27187899)
    (take : Records D q P R.attach Subtype.val l (((t:ℝ)^2)⁻¹)) : False := by
  have many := h.many
  have ne : R.attach.Nonempty := Finset.card_pos.mp (by rw [card_attach]; exact (Nat.zero_le _).trans_lt many)
  obtain ⟨r,kp,M,_,drop,rec⟩ := h.repeat (fun x _ => x.property) ne rk take 74000000
  have one : r.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply Subtype.ext
    by_contra e
    exact (h.apart x x.property y y.property e).not_ge
      ((factor_close (by omega) (turn_small big dim) drop (rec _ hx _ hy)).trans (turn_close big m))
  have small := kp.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (turn_fee_fit big fee)))
  rw [card_attach] at small
  exact many.not_ge (small.trans (mul_le_of_le_one_right (Nat.zero_le _) one))

end

/-! Letters in a common cell already agree on the bad part of a rotated probe. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E}

theorem Turning.rotated (h : Turning t p q D R C δ)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (f : Fixed D id P.starProjection δ)
    (w : Z ∈ D^q) (x : X ∈ R) (y : Y ∈ R) (v : E) (hv : v ∈ P) :
    ‖((X*Z)⁻¹*(Y*Z)) v-v‖ ≤ 14*(tower t 26268770)⁻¹*‖v‖ := by
  have c : commError P.starProjection Z ≤ (tower t 26268770)⁻¹ := by
    rw [commError_as_conjugate]
    exact (stable_word f w).trans h.budget
  have a := proj_motion c hv
  have b := quiet_pair (h.free _ rk f _ y) (h.free _ rk f _ x)
    (show 0 ≤ 5*(tower t 26268770)⁻¹ from mul_nonneg (by norm_num)
      (inv_nonneg.mpr (tower_pos _ _).le))
  let W := op Y-op X
  have g : ‖W‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have s := ((W*P.starProjection).le_opNorm (Z v)).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [Z.norm_map] at s
  have l := (W.le_opNorm (Pᗮ.starProjection (Z v))).trans
    (mul_le_mul g a (norm_nonneg _) (by norm_num))
  rw [← (X*Z).norm_map,map_sub]
  change ‖(X*Z) ((X*Z).symm ((Y*Z) v))-(X*Z) v‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖W (Z v)‖ ≤ _
  rw [← starProjection_add_starProjection_orthogonal (K:=P) (Z v),map_add]
  exact (norm_add_le _ _).trans ((add_le_add s l).trans (by
    have z := mul_nonneg (inv_nonneg.mpr (tower_pos t 26268770).le) (norm_nonneg v)
    linarith only [z]))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
