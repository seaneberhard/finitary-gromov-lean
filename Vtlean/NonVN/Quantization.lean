import Vtlean.NonVN.Relabel

/-!
# Deterministic quantization and conditional means

The downstream walk argument needs absolute constants only. Rounding
to centers is deterministic. A second-moment term will account for its
effect on all conditional means at once.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Info
open scoped RealInnerProductSpace
variable {Ω J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset Ω} {p q : Ω → ℝ} {f g : Ω → E} {V B : ℝ}
variable {t : Finset J} {w : J → ℝ} {r : J → Ω → ℝ} {l : Ω → Ω}

/-- An arbitrary deterministic approximation. -/
structure Rounding (s : Finset Ω) (f : Ω → E) (l : Ω → Ω) (B : ℝ) : Prop where
  pos : 0 < B
  stays : Stays s l
  close : ∀ x ∈ s, ‖f (l x)-f x‖ ≤ B

def error (f : Ω → E) (l : Ω → Ω) (x : Ω) := f (l x) - f x

theorem Law.mean_le (hp : Law s p) (h : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖mean s p f‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ s, p x * B := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp.nonneg _ hx)]
      exact mul_le_mul_of_nonneg_left (h _ hx) (hp.nonneg _ hx)
    _ = _ := by rw [←Finset.sum_mul,hp.mass,one_mul]

theorem mean_error (hl : Stays s l) (p : Ω → ℝ) (f : Ω → E) :
    mean s p (error f l) = mean s (push s p l) f - mean s p f := by
  rw [mean_push hl]
  simp only [mean,error,Function.comp_apply,smul_sub,Finset.sum_sub_distrib]

omit [InnerProductSpace ℝ E] in
theorem squared_triangle (v u : E) : ‖v-u‖^2 ≤ 2*‖v‖^2 + 2*‖u‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2).trans
    (by nlinarith [sq_nonneg (‖v‖-‖u‖)])

theorem Rounding.variance (a : Rounding s f l B) (hp : Law s p)
    (h : Variance s p f V) (hB : B^2 ≤ V) : Variance s (push s p l) f (4*V) := by
  intro z
  let m := mean s p f
  have he := moment_shift (hp.push a.stays) f m z
  apply le_trans (show moment s (push s p l) f (mean s (push s p l) f) z ≤
    moment s (push s p l) f m z by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _))
  rw [moment_push a.stays]
  calc
    _ ≤ ∑ x ∈ s, (2*(p x*⟪z,f x-m⟫^2)+p x*(2*B^2*‖z‖^2)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hu : ⟪z,f (l x)-f x⟫^2 ≤ ‖z‖^2*B^2 := by
        rw [←mul_pow,←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (a.close _ hx) (norm_nonneg _))) 2
      have hv : ⟪z,f (l x)-m⟫^2 ≤ 2*⟪z,f x-m⟫^2+2*B^2*‖z‖^2 := by
        have hr : ⟪z,f (l x)-m⟫ = ⟪z,f (l x)-f x⟫ + ⟪z,f x-m⟫ := by
          simp only [inner_sub_right]
          ring
        rw [hr]
        nlinarith [sq_nonneg (⟪z,f (l x)-f x⟫-⟪z,f x-m⟫)]
      exact (mul_le_mul_of_nonneg_left hv (hp.nonneg x hx)).trans (le_of_eq (by ring))
    _ = 2 * moment s p f m z + 2*B^2*‖z‖^2 := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hp.mass,one_mul]
      rfl
    _ ≤ 4*V*‖z‖^2 := by
      have hm : moment s p f m z ≤ V*‖z‖^2 := h z
      nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg ‖z‖)]

theorem Rounding.shift (a : Rounding s f l B) (hp : Law s p) (hq : Law s q)
    (hu : ‖mean s p f - mean s q f‖^2 ≤ V) (hB : B^2 ≤ V) :
    ‖mean s (push s p l) f - mean s (push s q l) f‖^2 ≤ 10*V := by
  have hp' : ‖mean s p (error f l)‖ ≤ B := hp.mean_le a.close
  have hq' : ‖mean s q (error f l)‖ ≤ B := hq.mean_le a.close
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_of_le hq' hp') 2
  have hx := squared_triangle (mean s p f - mean s q f)
    (mean s q (error f l) - mean s p (error f l))
  have heq : (mean s p f - mean s q f) -
      (mean s q (error f l) - mean s p (error f l)) =
      mean s (push s p l) f - mean s (push s q l) f := by
    rw [mean_error a.stays,mean_error a.stays]
    abel
  rw [heq] at hx
  nlinarith

theorem Mixture.spread (h : Mixture s t q w r) (f : Ω → E) :
    ∑ j ∈ t, w j * ‖Info.mean s (r j) f - Info.mean s q f‖^2 =
      (∑ j ∈ t, w j * ‖Info.mean s (r j) f‖^2) - ‖Info.mean s q f‖^2 := by
  have he : ∑ j ∈ t, w j * ⟪Info.mean s (r j) f, Info.mean s q f⟫ =
      ‖Info.mean s q f‖^2 := by
    have hh := sum_inner (𝕜:=ℝ) t (fun j => w j • Info.mean s (r j) f) (Info.mean s q f)
    rw [h.mean f,real_inner_self_eq_norm_sq] at hh
    simpa only [real_inner_smul_left] using hh.symm
  simp only [norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (w _) (2:ℝ)]
  rw [←Finset.mul_sum,he,←Finset.sum_mul,h.labels.mass]
  ring

/-- The additive correction is in [0,1]. It charges all changes of the
conditional expectation of the rounding error only once. -/
def score (s : Finset Ω) (q : Ω → ℝ) (f : Ω → E) (l : Ω → Ω) (B : ℝ) :=
  entropy s (push s q l) + 1 - ‖mean s q (error f l)‖^2/B^2

theorem Rounding.score_nonneg (a : Rounding s f l B) (hp : Law s p) :
    0 ≤ score s p f l B := by
  have he : ‖mean s p (error f l)‖^2 ≤ B^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hp.mean_le a.close) _
  exact sub_nonneg.mpr ((div_le_one_of_le₀ he (sq_nonneg _)).trans
    (le_add_of_nonneg_left (hp.push a.stays).entropy_nonneg))

theorem score_le (s : Finset Ω) (q : Ω → ℝ) (f : Ω → E) (l : Ω → Ω) (B : ℝ) :
    score s q f l B ≤ entropy s (push s q l)+1 :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Mixture.score_drop (h : Mixture s t q w r) (f : Ω → E) (l : Ω → Ω) (B : ℝ) :
    score s q f l B - ∑ j ∈ t, w j * score s (r j) f l B =
      (entropy s (Info.push s q l) - ∑ j ∈ t, w j * entropy s (Info.push s (r j) l)) +
      (∑ j ∈ t, w j * ‖Info.mean s (r j) (error f l) - Info.mean s q (error f l)‖^2)/B^2 := by
  rw [h.spread]
  simp only [score,mul_sub,mul_add,mul_one,←mul_div_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,h.labels.mass,←Finset.sum_div]
  ring

theorem Mixture.score_mono (h : Mixture s t q w r) (a : Rounding s f l B) :
    ∑ j ∈ t, w j * score s (r j) f l B ≤ score s q f l B := by
  rw [←sub_nonneg,h.score_drop]
  exact add_nonneg (h.push a.stays).nonneg
    (div_nonneg (Finset.sum_nonneg (fun _ hj => mul_nonneg (h.labels.nonneg _ hj) (sq_nonneg _)))
      (sq_nonneg _))

/-- A single revelation. The error term is the drop of a conditional
potential, so no error proportional to the number of steps appears. -/
theorem Mixture.rounded_shift (h : Mixture s t q w r) (a : Rounding s f l B)
    (hB : B^2 ≤ V) (hq : Variance s q f V) (hr : ∀ j ∈ t, Variance s (r j) f V)
    (hu : ∀ j ∈ t, ‖Info.mean s (r j) f - Info.mean s q f‖^2 ≤ V) :
    ∑ j ∈ t, w j * ‖Info.mean s (r j) f - Info.mean s q f‖^2 ≤
      72*V*(score s q f l B - ∑ j ∈ t, w j * score s (r j) f l B) := by
  have hb := pow_pos a.pos 2
  have hV := hb.trans_le hB
  let I := entropy s (Info.push s q l) - ∑ j ∈ t, w j * entropy s (Info.push s (r j) l)
  let D := ∑ j ∈ t, w j * ‖Info.mean s (r j) (error f l) - Info.mean s q (error f l)‖^2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ hj => mul_nonneg (h.labels.nonneg _ hj) (sq_nonneg _)
  have hdiv : 2*D ≤ 72*V*(D/B^2) := by
    rw [←mul_div_assoc,le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left hB hD,mul_nonneg hV.le hD]
  have hround := (h.push a.stays).mean_shift (by positivity : 0 ≤ 4*V)
    (a.variance h.marginal hq hB) (fun j hj => a.variance (h.components j hj) (hr j hj) hB)
    (fun j hj => a.shift (h.components j hj) h.marginal (hu _ hj) hB)
  rw [h.score_drop,mul_add]
  calc
    _ ≤ 2*(∑ j ∈ t, w j * ‖Info.mean s (Info.push s (r j) l) f -
          Info.mean s (Info.push s q l) f‖^2) + 2*D := by
      unfold D
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mul_left_comm (2:ℝ),mul_left_comm (2:ℝ),←mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.labels.nonneg j hj)
      have he := squared_triangle (Info.mean s (Info.push s (r j) l) f -
          Info.mean s (Info.push s q l) f)
        (Info.mean s (r j) (error f l) - Info.mean s q (error f l))
      refine le_trans (le_of_eq (congrArg (fun z : E => ‖z‖^2) ?_)) he
      rw [mean_error a.stays,mean_error a.stays]
      abel
    _ ≤ 72*V*I+72*V*(D/B^2) := add_le_add
      ((mul_le_mul_of_nonneg_left hround (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by unfold I; ring))) hdiv

end Info

end Vtlean.NonVN
