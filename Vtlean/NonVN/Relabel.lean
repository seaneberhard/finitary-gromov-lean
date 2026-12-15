import Vtlean.NonVN.MeanShift

/-!
# Deterministic coarsening of finite distributions

A relabeling on the common sample set preserves mixtures. Conditional
laws at distinct times can therefore use a single fixed relabeling.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Info
variable {Ω J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset Ω} {p q : Ω → ℝ} {f : Ω → E}
variable {t : Finset J} {w : J → ℝ} {r : J → Ω → ℝ} {l : Ω → Ω}

def push (s : Finset Ω) (p : Ω → ℝ) (l : Ω → Ω) (y : Ω) : ℝ := by
  classical
  exact ∑ x ∈ s, if l x = y then p x else 0

def Stays (s : Finset Ω) (l : Ω → Ω) : Prop := ∀ x ∈ s, l x ∈ s

theorem sum_push {A : Type*} [AddCommMonoid A] [Module ℝ A] (hl : Stays s l)
    (p : Ω → ℝ) (g : Ω → A) :
    ∑ y ∈ s, push s p l y • g y = ∑ x ∈ s, p x • g (l x) := by
  classical
  simp only [push,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [hl x hx]

theorem sum_push_mul (hl : Stays s l) (p g : Ω → ℝ) :
    ∑ y ∈ s, push s p l y * g y = ∑ x ∈ s, p x * g (l x) :=
  sum_push hl p g

theorem Law.push (hp : Law s p) (hl : Stays s l) : Law s (Info.push s p l) := by
  classical
  constructor
  · intro y _
    exact Finset.sum_nonneg fun x hx => ite_nonneg (hp.nonneg x hx) le_rfl
  · simpa only [mul_one,hp.mass] using sum_push_mul hl p (fun _ => 1)

theorem Mixture.push (h : Mixture s t q w r) (hl : Stays s l) :
    Mixture s t (Info.push s q l) w (fun j => Info.push s (r j) l) := by
  classical
  refine ⟨h.labels,h.pos,fun _ hj => (h.components _ hj).push hl,?_⟩
  intro y hy
  simp only [Info.push,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases he : l x = y
  · simpa [he] using h.mix x hx
  · simp [he]

theorem mean_push (hl : Stays s l) (p : Ω → ℝ) (f : Ω → E) :
    mean s (push s p l) f = mean s p (f ∘ l) := sum_push hl _ _

theorem moment_push (hl : Stays s l) (p : Ω → ℝ) (f : Ω → E) (a z : E) :
    moment s (push s p l) f a z = moment s p (f ∘ l) a z :=
  sum_push_mul hl p (fun y => (inner ℝ z (f y-a))^2)

theorem Mixture.mean (h : Mixture s t q w r) (f : Ω → E) :
    ∑ j ∈ t, w j • Info.mean s (r j) f = Info.mean s q f := by
  simp only [Info.mean,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x hx => by rw [←Finset.sum_smul,h.mix x hx])

theorem Law.one_le_card (h : Law s p) : 1 ≤ (s.card : ℝ) := by
  have hn : s.Nonempty := by
    by_contra he
    have hu := h.mass
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hu
    norm_num at hu
  exact_mod_cast (show 1 ≤ s.card from Finset.card_pos.mpr hn)

theorem Law.entropy_nonneg (h : Law s p) : 0 ≤ entropy s p := by
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro x hx
  have hu : p x ≤ 1 := (Finset.single_le_sum h.nonneg hx).trans_eq h.mass
  exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg _ hx) (log_nonpos (h.nonneg _ hx) hu)

/-- Mix a code for the centers with a fallback code for every point. -/
def reference (s K : Finset Ω) (x : Ω) : ℝ := by
  classical
  exact 1/(2*s.card) + if x ∈ K then (1:ℝ)/(2*K.card) else 0

def outside (s : Finset Ω) (p : Ω → ℝ) (K : Finset Ω) : ℝ := by
  classical
  exact ∑ x ∈ s, if x ∈ K then 0 else p x

theorem reference_pos {K : Finset Ω} (hs : s.Nonempty) (x : Ω) : 0 < reference s K x := by
  classical
  have h := Finset.card_pos.mpr hs
  unfold reference
  split <;> positivity

theorem reference_law {K : Finset Ω} (hK : K ⊆ s) (hne : K.Nonempty) :
    Law s (reference s K) := by
  classical
  have hs := hne.mono hK
  have hk : 0 < (K.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hs' : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨fun _ _ => (reference_pos hs _).le,?_⟩
  unfold reference
  have he : s.filter (· ∈ K) = K := by ext x; simp; exact fun y => hK y
  rw [Finset.sum_add_distrib,←Finset.sum_filter,he,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

theorem Law.code (hp : Law s p) (hr : Law s q) (hpos : ∀ x ∈ s, 0 < q x) :
    entropy s p ≤ ∑ x ∈ s, p x * (-log (q x)) := by
  have habs : ∀ x ∈ s, q x = 0 → p x = 0 := fun x hx he => ((hpos x hx).ne' he).elim
  have hk := kl_nonneg hp hr habs
  rw [kl_difference habs] at hk
  simp only [mul_neg,Finset.sum_neg_distrib]
  linarith

/-- Entropy of a quantized observation. K consists of the good inputs,
M of their centers. Bad observations may keep an arbitrary label in s. -/
theorem entropy_label {M K : Finset Ω} (hp : Law s p) (hl : Stays s l)
    (hM : M ⊆ s) (hm : M.Nonempty) (hgood : ∀ x ∈ K, l x ∈ M) :
    entropy s (push s p l) ≤ log 2 + log (M.card:ℝ) + outside s p K * log (s.card:ℝ) := by
  classical
  have hs := hm.mono hM
  have hsp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hmp : 0 < (M.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hm)
  have hm1 : 1 ≤ (M.card : ℝ) := by exact_mod_cast (show 1 ≤ M.card from Finset.card_pos.mpr hm)
  have hbase := (hp.push hl).code (reference_law hM hm) (fun x _ => reference_pos hs x)
  rw [sum_push_mul hl] at hbase
  apply hbase.trans
  calc
    _ ≤ ∑ x ∈ s, (p x * (log 2 + log (M.card:ℝ)) +
        (if x ∈ K then 0 else p x) * log (s.card:ℝ)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases he : x ∈ K
      · rw [ite_eq_left he,zero_mul,add_zero]
        apply mul_le_mul_of_nonneg_left _ (hp.nonneg x hx)
        have hu : 1/(2*(M.card:ℝ)) ≤ reference s M (l x) := by
          unfold reference
          rw [ite_eq_left (hgood x he)]
          exact le_add_of_nonneg_left (by positivity)
        have hh := log_le_log (by positivity) hu
        rw [one_div,log_inv,log_mul (by norm_num) hmp.ne'] at hh
        linarith
      · rw [ite_eq_right he,←mul_add]
        apply mul_le_mul_of_nonneg_left _ (hp.nonneg _ hx)
        have hu : 1/(2*(s.card:ℝ)) ≤ reference s M (l x) := by
          unfold reference
          apply le_add_of_nonneg_right
          split <;> positivity
        have hh := log_le_log (by positivity) hu
        rw [one_div,log_inv,log_mul (by norm_num) hsp.ne'] at hh
        linarith [log_nonneg hm1]
    _ = _ := by
      unfold outside
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hp.mass,one_mul]

end Info

end Vtlean.NonVN
