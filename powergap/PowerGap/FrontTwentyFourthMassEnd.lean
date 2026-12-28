/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentyFourthMassFinal

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentyFourth

/-! The sharper bound pays for the next cutoff. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem square_cut {d : ℕ} (big : 120000000 ≤ t) (high : t^69899000 < d)
    (m : a^2 ≤ (d:ℝ)*power t 24510001) :
    a^2*(3/(d:ℝ))^2 ≤ invPower t 43355000 := by
  have b : 6000001 ≤ t := by omega
  have e : power t 69899000 ≤ (d:ℝ) := Nat.cast_le.mpr high.le
  have p := (power_pos b _).trans_le e
  refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
  rw [show (d:ℝ)*power t 24510001*(3/(d:ℝ))^2 = 9*power t 24510001*(d:ℝ)⁻¹ by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (power_pos b _) e)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (power_pos b _).le)).trans
    (power_inv_gain b (by decide) (by norm_num))

end

/-! On the normalized contraction only the loss from geometric thresholds enters the frame estimate. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

theorem normalized_square {c : ℝ} {d : ℕ} (big : 120000000 ≤ t) (high : t^69899000 < d)
    (h : TripleFlat z (c*(3/(d:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀))
    (m : (a*c)^2 ≤ (d:ℝ)*power t 24510001) (en : a^2 * ∑ x, ‖u x‖^2 = 1) :
    power t 43305000 * ‖mat (raw (fun x => a • u x))‖ ≤ 1/8 ∧
    ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) (fun x => a • u x) ≤ invPower t 43304699 := by
  have e : a^2*(c*(3/(d:ℝ)))^2 ≤ invPower t 43355000 := by
    convert square_cut big high m using 1
    ring
  obtain ⟨l,q⟩ := normalization_margin big
  refine ⟨?_,?_⟩
  · have f := ((h.first_bound w eq).scale a).op (by positivity)
    exact (mul_le_mul_of_nonneg_left (f.trans e) (power_pos (by omega) _).le).trans l
  intro o ho
  rw [scale_purity]
  refine (mul_le_mul_of_nonneg_left (h.cuts w eq o ho) (sq_nonneg _)).trans ?_
  rw [show (a^2)^2*((c*(3/(d:ℝ)))^2*∑ x, ‖u x‖^2) =
      a^2*(c*(3/(d:ℝ)))^2 * (a^2*∑ x, ‖u x‖^2) by ring,en,mul_one]
  exact e.trans q

end

/-! The weaker cubic bound suffices for the motion. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem normal_square {d : ℕ} (big : 120000000 ≤ t) (dim : (d:ℝ) ≤ testScale t)
    (p : 0 ≤ ε) (m : a^2 ≤ (d:ℝ)*power t 49020001) :
    a*(testScale t^30*ε) ≤ testScale t^60*ε := by
  have b : 6000001 ≤ t := by omega
  have f : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  have l := (pair_room big).2
  have vp := (pair_room big).1
  have x : power t 49020001 ≤ testScale t :=
    (power_mono b (by decide : 49020001 ≤ (70250000:ℕ))).trans
      (l.1.trans ((le_self_pow₀ (by linarith : 1 ≤ pairScale t)
        (by decide : (11:ℕ) ≠ 0)).trans l.2))
  have w : a ≤ testScale t := le_of_sq_le_sq (m.trans
    ((mul_le_mul dim x (power_pos b _).le (by linarith)).trans_eq (sq _).symm)) (by linarith)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ ap (by decide)))

end

/-! Use the squared covariance and the two separate estimates for the rescaling. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem Selected.no_square_fourth {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^70492700) (stop : k+37 ≤ t)
    (h : TripleFlat y (c*(3/(finrank ℝ E:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ j, x j = doubleRow b₀ y (j i₀) (j j₀) (j k₀))
    (support : ∀ j, x j ∈ Pᗮ)
    (high : invPower t 16340000 < ρ)
    (cost : ρ^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2)
    (light : (invPower t 8170000)^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^30 * tightTime t k η i)) : False := by
  have big := z.big
  have fp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos (by omega) 69899000).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨a,ap,j,m,m₁⟩ := mass_normalize_band (h:=8170000) (k:=49020001) (j:=24510001) (by omega) high fp
    (sq_nonneg _) cost light (by decide) (by decide)
  rw [← w.energy eq] at j
  obtain ⟨fl,cuts⟩ := normalized_square z.big z.high h w eq m₁ j
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have v := (move.scale ap.le).relax (normal_square big z.test_room.2.1 tp m)
  refine d.forbid_cuts z cap stop d.same ((scale_energy a x).trans j)
    (fun i => Pᗮ.smul_mem _ (support i)) v ?_ fl cuts
  rw [w.card]
  exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) t)

end

/-! A listed tensor can now be tested using the mass and scaled covariance. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

theorem Selected.no_square_listed {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^70492700) (stop : k+37 ≤ t)
    (h : TripleFlat z₁ (c*(3/(finrank ℝ E:ℝ)))) (eq : Listed tag b₀ x L₀ z₁)
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 16340000 < ρ)
    (cost : ρ^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (light : (invPower t 8170000)^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^20 * tightTime t k η i)) : False := by
  refine d.no_square_fourth z cap stop h (lone_three tag) eq.twin
    (twin_support support b₀ {tag}) high cost light ?_
  refine (move.twin en {tag}).relax ?_
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have a := z.test_room.1
  have q : 2 ≤ testScale t := by linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tp
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

end

/-! The screened contractions obey the claimed purity cutoff. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable {i₀ j₀ : ↥o}

theorem Selected.no_square_triple (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^70492700) (stop : k+37 ≤ t)
    (h : TwoIndex i₀ j₀)
    (flat : SliceFlat (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 16340000 < purity (splitSet o D₀) x)
    (move : Steady (relatives u B) b₀ x (20 * tightTime t k η i)) : False := by
  have big := z.big
  have large : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos large 69899000).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have j : power t 24510000 ≤ testScale t :=
    (power_mono large (by decide : 24510000 ≤ 69899000)).trans
      ((Nat.cast_le.mpr z.high.le).trans z.test_room.2.1)
  have q : 1 ≤ (invPower t 8170000)^3 * testScale t := by
    rw [← div_le_iff₀ (dp.trans_le z.test_room.2.1),one_div]
    rw [invPower_pow]
    exact (inv_anti₀ (power_pos large _) j).trans (invPower_mono large (by decide))
  have grade : (invPower t 8170000)^2 ≤ purity (splitSet o D₀) x := by
    rw [invPower_pow]
    exact (invPower_mono large (by decide)).trans high.le
  obtain ⟨v,y,c,l,r,e,m,f,w,a⟩ := h.band flat across support en move
    z.test_room.1 dp z.test_room.2.1 (invPower_pos large 8170000)
    grade q tp
  exact d.no_square_listed z cap stop f l r e high w a m

end

/-! All three input estimates needed for the large covariance follow from the one-slot estimate. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [Nonempty D₀] in
theorem Selected.projected_slices (d : Selected t k (t^70492700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    {i₀ j₀ : ↥o} (h : TwoIndex i₀ j₀) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)))
      (3/(finrank ℝ E:ℝ)) := by
  have a := (reframe_total (Sketch.splitAt i₀.val D₀) b₀ x).le.trans en
  exact h.project al (d.moving_slots z stop ext a (move.pairs i₀.val))

theorem Selected.screened_bound (d : Selected t k (t^70492700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (size : o.card = 2)
    (moving : Steady (relatives u B) b₀ (screened z₀ o (Cᗮ.starProjection ∘ x))
      (20 * tightTime t k η i)) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 16340000 := by
  obtain ⟨i₀,j₀,h⟩ := choose_pair size
  have step₀ : k+1 ≤ t := by omega
  by_contra! high
  exact d.no_square_triple z le_rfl stop h (d.projected_slices z step₀ ext al en move h)
    (h.across (d.projected_slices z step₀ ext al en move h.swap))
    (fun j => orthogonal_le ext.le (Cᗮ.smul_mem _ (proj_mem Cᗮ (x j))))
    ((masked_energy C o z₀ x).trans en) high moving

end

/-! No spread, supported, steady tensor of low order can be harmonic in every output-input pair. -/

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

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable [Finite I]

theorem Selected.no_harmonic (d : Selected t k (t^70492700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^69825000) (mat (raw x))) : False := by
  obtain ⟨o,size,high⟩ := d.steady_triple z stop ext al en support harm move ord spread
  obtain ⟨p₀,a₀,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have m := move.twice en al fix size (a₀.trans r₀) tp
  exact high.not_ge (d.screened_bound z stop ext al en move size m)

end

end TwentyFourth
end Front
end BGT.Gap.Power.Rotations
