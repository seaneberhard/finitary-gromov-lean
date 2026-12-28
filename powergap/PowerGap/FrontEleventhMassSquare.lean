/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEleventhTwoScreens
public import PowerGap.FrontEleventhMassTravel
public import PowerGap.FrontEleventhMassSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Eleventh

/-! A gap for the spectral projection and its motion allowance. -/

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

variable {τ d : ℝ}

theorem mass_margin (dp : 0 < d) (dim : d ≤ τ)
    (q : 1 ≤ b*τ) :
    2*b/d + d^2*(τ^4)⁻¹ ≤ b*(3/d) := by
  have tp := dp.trans_le dim
  have a : d^3 ≤ b*τ^4 := calc
    _ ≤ τ^3 := pow_le_pow_left₀ dp.le dim _
    _ ≤ b*τ*τ^3 := le_mul_of_one_le_left (by positivity) q
    _ = _ := by ring
  have x : d^2*(τ^4)⁻¹ ≤ b/d := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) dp,← pow_succ]
    exact a
  linarith only [x,show 2*b/d+b/d=b*(3/d) by ring]

theorem mass_motion (h : 80000 ≤ τ) (dp : 0 < d) (dim : d ≤ τ) (nn : 0 ≤ δ) :
    40*δ+2*(d^4*(((τ^4)⁻¹)⁻¹*(40*δ))) ≤ τ^20*δ := by
  have tp : 1 ≤ τ := by linarith
  rw [inv_inv]
  refine le_trans (b:=40*δ+2*(τ^4*(τ^4*(40*δ)))) (by gcongr) ?_
  rw [show 40*δ+2*(τ^4*(τ^4*(40*δ))) = (40+80*τ^8)*δ by ring]
  refine mul_le_mul_of_nonneg_right ?_ nn
  have p := one_le_pow₀ tp (n:=8)
  calc
    _ ≤ τ*τ^8 := by nlinarith only [p,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ τ^8)]
    _ ≤ τ^20 := by rw [← pow_succ'];exact pow_le_pow_right₀ tp (by decide)

theorem mass_high (dp : 0 < d) (bp : 0 < b) (eq : b^2 = a) (u : a ≤ 1)
    (low : d*μ ≤ a^2) : 2*μ ≤ 2*b/d*a := by
  have v : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (u.trans_eq (by norm_num))) zero_le_one
  have ab : a ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le v
  have p := (sq_nonneg b).trans_eq eq
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  nlinarith only [low,mul_le_mul_of_nonneg_right ab p]

end

/-! The two alternatives give a square loss for the normalized frame bounds. -/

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

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.square (g : Listed tag b₀ u L z) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : SliceFlat z (b*(3/(finrank ℝ E:ℝ))))
    (across : TripleFlat z (3/(finrank ℝ E:ℝ))) (bp : 0 ≤ b)
    (eq : b^2 = a) (p : 0 < a) (ea : ∑ i, ‖z i‖^2 = a)
    (recover : ∀ y : A₀ → E ⊗[ℝ] E, a ≤ 2*(∑ i, ⟪z i,y i⟫) →
      a^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2)
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (q : 1 ≤ a*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : A₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      a^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      a^2*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have small := ea.ge.trans (g.energy.ge.trans en)
  rcases le_total (a^2) ((finrank ℝ E:ℝ)*‖raw z‖^2) with hi|lo
  · have m := hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dp.le
      (by norm_num : (1:ℝ) ≤ 16)) (sq_nonneg _))
    have tp : 1 ≤ τ := by linarith
    refine ⟨u,z,1,g,supp,en,mov.relax (mul_le_mul_of_nonneg_right
      ((by linarith : 40 ≤ τ).trans (le_self_pow₀ tp (by decide))) nn),by simpa using across,?_,?_⟩
    · rw [pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg _) small).trans m
    simpa using m
  have pos : 0 < b := lt_of_le_of_ne bp (by intro x;rw [← x] at eq; nlinarith only [eq,p])
  have w : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (small.trans_eq (by norm_num))) zero_le_one
  have ab : a ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp w
  have margin := mass_margin dp dim (q.trans (mul_le_mul_of_nonneg_right ab (dp.le.trans dim)))
  have low := mass_high dp pos eq small lo
  rw [← ea] at low
  obtain ⟨v,y,r,s,e,m,f,j⟩ := g.spectral supp mov en flat (by positivity) (by positivity) margin low
  rw [ea] at j
  have ry := recover y j
  refine ⟨v,y,b,r,s,e,m.relax (mass_motion h dp dim nn),f,ry,?_⟩
  rw [eq,← pow_succ]
  exact ry

end

/-! Separating the motion and frame bounds in the second contraction. -/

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

theorem mass_pay {w d m : ℝ} {i j k : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (nn : 0 ≤ w) (dn : 0 ≤ d) (mn : 0 ≤ m)
    (cost : a^j*w ≤ 16*d*m) (room : i*j < k) :
    w ≤ d*power t k*m := by
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (invPower_pos big i).le high.le j) nn).trans cost
  rw [invPower_pow,invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  calc
    _ ≤ power t (i*j)*(16*d*m) := v
    _ = d*(16*power t (i*j))*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dn) mn

theorem mass_normalize {d m c : ℝ} {i j k : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (cost : a^3 ≤ 16*d*m) (light : a^2*c^2 ≤ 16*d*m)
    (r : i*3 < k) (s : i*2 < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t k ∧ (e*c)^2 ≤ d*power t j := by
  have p := mass_pay big high zero_le_one dp.le mn (by rwa [mul_one]) r
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big k)) p
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mass_pay big high (sq_nonneg c) dp.le mn light s)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

/-! A square-loss alternative for a two-slot cut, including its covariance scaling. -/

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

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem TwoIndex.square (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (q : 1 ≤ purity (splitSet o D₀) u * τ) (nn : 0 ≤ δ) :
    ∃ (v : (Twin o → D₀) → E) (y : ((↥o → D₀) × D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed (leading i) b₀ v (h.rest D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      (purity (splitSet o D₀) u)^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      (purity (splitSet o D₀) u)^2*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have mix := h.mixing b₀ en
  have l := h.listed b₀ u
  have a := twin_norm b₀ o u (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o u f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ u).trans (pow_le_one₀ (by positivity) en))
  have p : 0 < purity (splitSet o D₀) u := pos_of_mul_pos_left (zero_lt_one.trans_le q) (by linarith)
  refine l.square (twin_support support b₀ o) ((move.twin en o).relax (by linarith)) m
    (h.slots_tight b₀ flat) (mix.slots (by positivity) flat across) (norm_nonneg _)
    (h.retained _ _) p (l.energy.symm.trans a) ?_ big dp dim q nn
  intro y gain
  rw [Module.finrank_eq_card_basis b₀.toBasis]
  exact mix.recover (h.retained b₀ u).le gain p

end

end Eleventh
end Front
end BGT.Gap.Power.Rotations
