/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldTrials
public import PowerGap.FoldEnergy

/-! A subproduct reducing the sum of the squared Hilbert--Schmidt
norms of the unsmoothed parts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

variable [FiniteDimensional ℝ E]

def energy (p : ℕ) (X : Rot E) (T : E →L[ℝ] E) := ‖vec (diff p X*T)‖^2

theorem energy_nonneg (p : ℕ) (X : Rot E) (T : E →L[ℝ] E) : 0 ≤ energy p X T :=
  sq_nonneg _

theorem energy_initial (pp : 0 < p) (X : Rot E) : energy p X 1 ≤ 4*(finrank ℝ E:ℝ) := by
  have h : ‖diff p X‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    exact diff_bound pp X
  rw [energy, mul_one]
  exact ((vec_bound _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (Nat.cast_nonneg _))).trans_eq (by ring)

theorem energy_pair (pp : 0 < p) (qq : 0 < q) (h : ce X U ≤ ε)
    (g : ce X V ≤ ε) (e : ud (X*U) V ≤ ε) (u : ‖A‖ ≤ 1) :
    energy p X (smooth q U*A) + energy p X (smooth q V*A) ≤
      2*(energy p X A/2 + loss p q ε*(finrank ℝ E:ℝ)) := by
  let b := stdOrthonormalBasis ℝ E
  have t (i : Fin (finrank ℝ E)) :
      ‖diff p X (smooth q U (A (b i)))‖^2 + ‖diff p X (smooth q V (A (b i)))‖^2 ≤
        ‖diff p X (A (b i))‖^2 + 2*loss p q ε := by
    have m := (maps_unit u (b i)).trans_eq (b.orthonormal.norm_eq_one i)
    exact (pair_energy pp qq h g e _).trans (add_le_add le_rfl
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (loss_nonneg _ _ ((ce.nonneg _ _).trans h)))
        ((pow_le_pow_left₀ (norm_nonneg _) m 2).trans_eq (one_pow _))))
  have step := Finset.sum_le_sum (s := univ) fun i _ => t i
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at step
  simp only [energy,vec_norm b,mul_apply_eq_comp]
  exact step.trans_eq (by ring)

variable {G : Type} [Group G] {rep : G →* Rot E} {C : Finset G}

def score (C : Finset G) (rep : G →* Rot E) (p : ℕ) (T : E →L[ℝ] E) :=
  ∑ Y ∈ C, energy p (rep Y) T

theorem score_first (C : Finset G) (rep : G →* Rot E) (pp : 0 < p) :
    score C rep p 1 ≤ C.card*(4*(finrank ℝ E:ℝ)) := by
  unfold score
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := C) (fun i _ => energy_initial pp (rep i)))

theorem score_one (h : score C rep p A ≤ 1/4) {Y : G} (hy : Y ∈ C) :
    ‖diff p (rep Y)*A‖ ≤ 1/2 := by
  have s := (single_le_sum (s := C) (f := fun i => energy p (rep i) A)
    (fun i _ => energy_nonneg _ _ _) hy).trans h
  have e : ‖vec (diff p (rep Y)*A)‖ ≤ 1/2 :=
    le_of_sq_le_sq (s.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)) (by norm_num)
  have z := mat_op (vec (diff p (rep Y)*A))
  rw [mat_vec] at z
  exact z.trans e

theorem score_step [DecidableEq G] (pp : 0 < p) (qq : 0 < q) (one : 1 ∈ C)
    (small : ∀ Y ∈ C, ∀ Z ∈ C, ce (rep Y) (rep Z) ≤ δ)
    (u : ‖A‖ ≤ 1) :
    ∃ W ∈ C^C.card, score C rep p (smooth q (rep W)*A) ≤
      score C rep p A/2 + C.card * (loss p q (C.card*δ)*(finrank ℝ E:ℝ)) := by
  let f := fun (i W : G) => energy p (rep i) (smooth q (rep W)*A)
  let eps := C.card*δ
  have t (i : G) (hi : i ∈ C) :
      trials C.toList (1:G) (f i) ≤ energy p (rep i) A/2 + loss p q eps*(finrank ℝ E:ℝ) := by
    apply trial_letter (rep := rep) (Y := i) (δ := δ) (ε := eps) _ (mem_toList.mpr hi)
    · intro P Q h g e
      exact energy_pair pp qq h g e u
    · exact fun W w => small i hi W (mem_toList.mp w)
    · simp [eps,ce,ud]
  have e := sum_le_sum t
  rw [← trials_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div] at e
  obtain ⟨W,hW,s⟩ := select (l := C.toList) one (fun _ z => mem_toList.mp z)
    (fun W => ∑ i ∈ C, f i W) 1
  rw [one_mul] at s
  rw [length_toList] at hW
  exact ⟨W,hW,s.trans e⟩

end BGT.Gap.Power.Rotations.ShortProbes
