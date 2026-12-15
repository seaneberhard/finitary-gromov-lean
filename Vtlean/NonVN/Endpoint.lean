import Vtlean.NonVN.Quantization

/-!
# Endpoint packing from successive conditional means

The effective observations are deterministic labels. Their entropy is
controlled using one code for the centers and another for the exceptions.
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

omit [InnerProductSpace ℝ E] in
/-- Choose centers in the good part of the original sample space. Retain
the original labels elsewhere so that the approximation is uniform. -/
theorem centers {K : Finset Ω} (hK : K ⊆ s) (hne : K.Nonempty) (f : Ω → E) (hB : 0 < B) :
    ∃ M : Finset Ω, M ⊆ K ∧ M.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → B < dist (f x) (f y)) ∧
      ∃ l : Ω → Ω, Rounding s f l B ∧ ∀ x ∈ K, l x ∈ M := by
  classical
  let sep := fun M : Finset Ω => ∀ x ∈ M, ∀ y ∈ M, x ≠ y → B < dist (f x) (f y)
  have hn : (K.powerset.filter sep).Nonempty := ⟨∅,by simp [sep]⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image _ Finset.card hn
  obtain ⟨hsub,hsep⟩ := Finset.mem_filter.mp hM
  have hm := Finset.mem_powerset.mp hsub
  have hcover : ∀ x ∈ K, ∃ y ∈ M, dist (f y) (f x) ≤ B := by
    intro x hx
    by_contra! hbad
    have hnx : x ∉ M := fun h => (hbad _ h).not_ge (by simpa using hB.le)
    have he : sep (insert x M) := by
      intro a ha0 b hb0 hne'
      rcases Finset.mem_insert.mp ha0 with rfl | ha <;>
        rcases Finset.mem_insert.mp hb0 with rfl | hb
      · contradiction
      · rw [dist_comm]
        exact hbad _ hb
      · exact hbad _ ha
      · exact hsep _ ha _ hb hne'
    exact (Finset.card_lt_card (Finset.ssubset_insert hnx)).not_ge
      (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hm),he⟩))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,_⟩ := hcover _ hx
  have hchoice : ∀ a, ∃ b, (a ∈ K → b ∈ M) ∧ (a ∉ K → b = a) ∧ ‖f b-f a‖ ≤ B := by
    intro a
    by_cases ha : a ∈ K
    · obtain ⟨b,hb,hu⟩ := hcover a ha
      exact ⟨b,fun _ => hb,fun h => (h ha).elim,by rwa [←dist_eq_norm]⟩
    · exact ⟨a,fun h => (ha h).elim,fun _ => rfl,by simpa using hB.le⟩
  choose l hl using hchoice
  refine ⟨M,hm,⟨y,hy⟩,hsep,l,⟨hB,?_,fun a _ => (hl a).2.2⟩,fun a => (hl a).1⟩
  intro a ha
  by_cases hu : a ∈ K
  · exact hK (hm ((hl a).1 hu))
  · rwa [(hl a).2.1 hu]

/-- Information lower bound at a node. Zero is always allowed. -/
def Credit (s : Finset Ω) (t : Finset J) (q : Ω → ℝ) (w : J → ℝ)
    (r : J → Ω → ℝ) (f : Ω → E) (B gain : ℝ) : Prop :=
  gain ≤ 0 ∨ ∃ V : ℝ, B^2 ≤ V ∧ Variance s q f V ∧
    (∀ j ∈ t, Variance s (r j) f V) ∧
    (∀ j ∈ t, ‖mean s (r j) f - mean s q f‖^2 ≤ V) ∧
    72*V*gain ≤ ∑ j ∈ t, w j * ‖mean s (r j) f - mean s q f‖^2

theorem Credit.le_drop {gain : ℝ} (hc : Credit s t q w r f B gain)
    (h : Mixture s t q w r) (a : Rounding s f l B) :
    gain ≤ score s q f l B - ∑ j ∈ t, w j * score s (r j) f l B := by
  rcases hc with hzero|⟨V,hB,hq,hr,hu,he⟩
  · exact hzero.trans (sub_nonneg.mpr (h.score_mono a))
  · have hv := (pow_pos a.pos 2).trans_le hB
    exact le_of_mul_le_mul_left (he.trans (h.rounded_shift a hB hq hr hu)) (by positivity)

variable {A : Type*} {N : ℕ}

/-- Conditional laws at prefixes, recorded by a finite state at each
time. The next letter has distribution w on t. States need not uniquely
determine the prefix, only its conditional observation law. -/
structure Process (s : Finset Ω) (t : Finset J) (p : Ω → ℝ) (w : J → ℝ)
    (A : Type*) (N : ℕ) where
  nodes : ℕ → Finset A
  mass : ℕ → A → ℝ
  obs : ℕ → A → Ω → ℝ
  next : A → J → A
  root : Law s p
  laws : ∀ i ≤ N, Law (nodes i) (mass i)
  valid : ∀ i ≤ N, ∀ a ∈ nodes i, Law s (obs i a)
  start : ∀ g : (Ω → ℝ) → ℝ, ∑ a ∈ nodes 0, mass 0 a * g (obs 0 a) = g p
  branches : ∀ i < N, ∀ a ∈ nodes i, Mixture s t (obs i a) w (fun j => obs (i+1) (next a j))
  step : ∀ i < N, ∀ g : A → ℝ, ∑ a ∈ nodes i, mass i a * (∑ j ∈ t, w j * g (next a j)) =
    ∑ b ∈ nodes (i+1), mass (i+1) b * g b

namespace Process
variable (P : Process s t p w A N)

def avg (i : ℕ) (g : A → ℝ) := ∑ a ∈ P.nodes i, P.mass i a * g a

def Gets (f : Ω → E) (B : ℝ) (gain : ℕ → A → ℝ) : Prop :=
  ∀ i < N, ∀ a ∈ P.nodes i,
    Credit s t (P.obs i a) w (fun j => P.obs (i+1) (P.next a j)) f B (gain i a)

theorem telescope {gain : ℕ → A → ℝ} (a : Rounding s f l B) (hc : P.Gets f B gain) :
    ∑ i ∈ Finset.range N, P.avg i (gain i) ≤ score s p f l B := by
  let Φ := fun i => P.avg i (fun state => score s (P.obs i state) f l B)
  have hi : Φ 0 = score s p f l B := P.start (fun q => score s q f l B)
  have hn : 0 ≤ Φ N := Finset.sum_nonneg fun x hx =>
    mul_nonneg ((P.laws N le_rfl).nonneg x hx) (a.score_nonneg (P.valid N le_rfl x hx))
  have hstep : ∀ i < N, P.avg i (gain i) ≤ Φ i - Φ (i+1) := by
    intro i h
    unfold Φ avg
    rw [←P.step i h (fun b => score s (P.obs (i+1) b) f l B),←Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left ((hc i h x hx).le_drop (P.branches i h x hx) a)
      ((P.laws i h.le).nonneg x hx)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (Φ i - Φ (i+1)) :=
      Finset.sum_le_sum fun i hi' => hstep i (Finset.mem_range.mp hi')
    _ = Φ 0 - Φ N := Finset.sum_range_sub' Φ N
    _ ≤ _ := by linarith

/-- Endpoint packing with deterministic quantization. Unlike independent
coordinate rounding this argument needs no dimension term. Its constant
72 is charged through Credit at each usable prefix. -/
theorem endpoint_packing {gain : ℕ → A → ℝ} {K : Finset Ω} (hK : K ⊆ s) (hne : K.Nonempty)
    (hB : 0 < B) (hc : P.Gets f B gain) :
    ∃ M : Finset Ω, M ⊆ K ∧ M.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → B < dist (f x) (f y)) ∧
      (∑ i ∈ Finset.range N, P.avg i (gain i)) - (1+log 2+outside s p K*log (s.card:ℝ)) ≤
        log (M.card:ℝ) := by
  obtain ⟨M,hm,hne',hsep,l,ha,hl⟩ := centers hK hne f hB
  have hs := entropy_label P.root ha.stays (hm.trans hK) hne' hl
  have he := (P.telescope ha hc).trans (score_le _ _ _ _ _)
  exact ⟨M,hm,hne',hsep,by linarith⟩

end Process

end Info

end Vtlean.NonVN
