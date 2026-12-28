/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassFrame
public import PowerGap.FrontTwentySeventhMassDiscard

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The paired rows record at least the cube of the original purity. -/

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

theorem Mixing.moment {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (en : ∑ i, ‖z i‖^2 = a) (pos : 0 < a) :
    a^3 ≤ ‖raw (groupedRows z)‖^2 := by
  have eq : (∑ j, ⟪groupedRows z j,groupedRows z j⟫) = a := by
    rw [← en,Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply,real_inner_self_eq_norm_sq]
  have w := weighted_pair (y:=groupedRows z) h.weights h.grouped
  rw [eq] at w
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (‖raw (groupedRows x)‖*‖raw (groupedRows z)‖)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) w 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right balance (sq_nonneg _)

theorem trim_lower {r₀ d m l : ℝ} (p : 0 < r₀) (hn : 0 ≤ l)
    (loss : 8*l ≤ r₀*(3-b)) (bp : 0 < b)
    (split : r₀^2 ≤ 2*(d*m) + 2*l^2) : r₀^2 ≤ 16*d*m := by
  have h : 8*l ≤ 3*r₀ := by nlinarith only [loss,mul_pos p bp]
  nlinarith only [split,pow_le_pow_left₀ (by positivity : 0 ≤ 8*l) h 2,sq_nonneg r₀]

end

/-! A separated low spectral subspace with simultaneous energy and marginal bounds. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {r₀ d γ : ℝ}

theorem axis_some (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (cost : ‖raw (groupedRows y)‖ = r₀)
    (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d) (rp : 0 < r₀)
    (bp : 0 < b) (eq : b^2 = r₀) (bs : b ≤ 1)
    (gp : 0 < γ) (margin : ∀ w : ℝ, b ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d))
    (small : 16*d*‖raw y‖^2 ≤ r₀) :
    ∃ (w : ℝ) (s : Finset ι), b ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      r₀*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : b ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < r₀*w^2 := by
    have wp := bp.trans_le h
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,hi,lt⟩ := below b le_rfl
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/b) (by norm_num : (1:ℝ) < 2)
  have top := ((div_lt_iff₀ bp).mp h).le
  have lim := dyadic_tail diag bp dp rp small (fun w hw _ => by
    obtain ⟨r,z,m⟩ := below w hw
    exact ⟨r,z,m.le⟩) n le_rfl (by linarith) top s hi
  have p := grouped_trim (axis f s) y
  rw [cost,card] at p
  rw [eq,← sq] at lt
  exact lt.not_ge (trim_lower rp (by positivity) lim bp p)

end

/-! Choose a spectral threshold across all scales down to the square root of the grouped moment. -/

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

theorem Listed.band {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : ∀ b : ℝ, 0 < b → ‖raw (groupedRows x)‖ ≤ b^2 →
      SliceFlat x (b*(3/(finrank ℝ E:ℝ))))
    (across : TripleFlat x (3/(finrank ℝ E:ℝ))) (ep : 0 < η)
    (high : η^2 ≤ a)
    (moment : a^3 ≤ ‖raw (groupedRows x)‖^2)
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      a^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  let r₀ := ‖raw (groupedRows x)‖
  let b := √r₀
  have e := g.energy.ge.trans en
  have rp : η^3 ≤ r₀ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) high 3).trans moment
  have rpos := lt_of_lt_of_le (by positivity) rp
  have rs : r₀ ≤ 1 := le_of_sq_le_sq ((grouped_cost x).trans
    (pow_le_pow_left₀ (by positivity) e 2)) zero_le_one
  have eq : b^2 = r₀ := Real.sq_sqrt rpos.le
  have bp : 0 < b := Real.sqrt_pos_of_pos rpos
  have bs : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (rs.trans_eq (by norm_num))) zero_le_one
  rcases le_total r₀ (16*(finrank ℝ E:ℝ)*‖raw x‖^2) with hi|lo
  · have tp : 1 ≤ τ := by linarith
    refine ⟨u,x,1,g,supp,en,mov.relax (mul_le_mul_of_nonneg_right
      ((by linarith : 40 ≤ τ).trans (le_self_pow₀ tp (by decide))) nn),by simpa using across,?_,?_⟩
    · exact moment.trans (((sq r₀).le.trans (mul_le_of_le_one_right rpos.le rs)).trans hi)
    simpa using rp.trans hi
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have margin (w : ℝ) (hw : b ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    have rb : r₀ ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le bs
    exact mass_margin dp dim (q.trans (mul_le_mul_of_nonneg_right
      (rp.trans (rb.trans hw)) (dp.le.trans dim)))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := axis_some d e (r₀:=r₀) rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) rpos bp eq bs (by positivity) margin lo
  have wp := bp.trans_le hw
  have kw : r₀ ≤ w^2 := eq.ge.trans (pow_le_pow_left₀ bp.le hw _)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨(flat w wp kw).trim d b₀ s,ap,axis_frame d lo₀ ap⟩,?_,?_⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  · intro V hV
    have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
    rw [dim₀,← pow_mul] at t₀
    exact t₀
  · exact moment.trans ((sq r₀).le.trans ((mul_le_mul_of_nonneg_left kw rpos.le).trans pay))
  exact (mul_le_mul_of_nonneg_right rp (sq_nonneg w)).trans pay

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
