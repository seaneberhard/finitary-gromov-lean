/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFourthCapture

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! The scalar block inherits rigidity for all relatives. A common fixed plane gives the word test. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')] {P : Submodule ℝ E'}

theorem Chosen.rigid (u : Shrink v₁ v₂ (2^(t^101012800))) :
    Rigid (relatives v₂ D₁) (fun U => op U) (t^73825000) (ρ-4*st.frames.track h) := by
  obtain ⟨b,hb⟩ := u.2.1
  exact fun P test => (cut.cells_all u b hb).1 P (fun _ hi => test _ (rel_pair hb hi))

theorem Chosen.quiet (u : Shrink v₁ v₂ (2^(t^101012800))) (rank : finrank ℝ P ≤ t^73899000)
    (a : Fixed (relatives v₂ D₁) id P.starProjection (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  obtain ⟨b,hb⟩ := u.2.1
  have z : Preserves v₂ D₁ (D₁ b) Pᗮ (st.frames.test h) := by
    apply preserves_of_commutes
    intro i hi
    rw [opposite,norm_sub_rev]
    have m := a _ (rel_pair hb hi)
    unfold commError at m
    rw [id_eq,map_mul] at m
    exact m
  have v := cut.family u (by rw [orthogonal_orthogonal]; exact rank) z
  rw [orthogonal_orthogonal] at v
  exact v

end

/-! Dimension and tolerance reserves on every scalar block. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.limits :
    5*t^73825000 ≤ finrank ℝ E' ∧ (finrank ℝ E':ℝ) ≤ tower t 26638940 ∧
    st.frames.test h ≤ ρ-4*st.frames.track h := by
  obtain ⟨low,up,_⟩ := cut.size
  have a := st.big
  have b := st.powers.2.1
  refine ⟨?_,(Nat.cast_le.mpr up).trans st.powers.2.2.2.1,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans low.le))
  · linarith only [cut.time.2.2,cut.time.1,st.frames.ep _ cut.stage]

theorem Chosen.reserve (small : k ≤ t) :
    st.frames.track h*(tower t 26638940)^k ≤ st.frames.test h :=
  mul_le_mul_of_nonneg_left (tower_raise st.powers.1 (by decide) small) cut.time.1.le

theorem Chosen.limit (small : k+30 ≤ t) :
    (tower t 26638940)^30*(st.frames.track h*(tower t 26638940)^k) ≤
      st.frames.track h*(tower t 26638940)^(k+30) ∧
    st.frames.track h*(tower t 26638940)^(k+30) ≤ st.frames.test h := by
  refine ⟨?_,cut.reserve small⟩
  rw [pow_add]
  exact le_of_eq (by ring)

end

/-! Every affordable subfamily admits a common scalar-compatible exceptional subspace. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

variable [DecidableEq (Rot E')]

theorem Chosen.capture (u : Shrink v₁ v₂ (2^(t^101012800))) (small : k+30 ≤ t) :
    ∃ P : Submodule ℝ E', finrank ℝ P ≤ t^73825000 ∧ forbidden J₁ K₁ P = P ∧
      Fixed (relatives v₂ D₁) id P.starProjection
        (st.frames.track h*(tower t 26638940)^(k+30)) ∧
      Captures (relatives v₂ D₁) id (t^73825000)
        (st.frames.track h*(tower t 26638940)^k)
        ((tower t 26638940)⁻¹+(tower t 26638940)⁻¹) P := by
  have left : Central v₂ D₁ J₁ := fun _ hi => cut.left _ (u.1 hi)
  have right : Central v₂ D₁ K₁ := fun _ hi => cut.right _ (u.1 hi)
  have cast : ((2^(t^26638940):ℕ):ℝ) = tower t 26638940 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,tower]
  obtain ⟨rk,dim,test⟩ := cut.limits
  obtain ⟨e,f⟩ := cut.limit small
  have z := field_capture cut.units (fun _ v => central_rel left v)
    (fun _ v => central_rel right v) (cut.rigid u) rk
    (m:=2^(t^26638940)) (by rw [cast]; exact tower_big st.powers.1 _ (by decide))
    (by rw [cast]; exact dim) (mul_nonneg cut.time.1.le
      (pow_nonneg (tower_pos _ 26638940).le k)) (by rw [cast]; exact e.trans (f.trans test))
  rw [cast] at z
  obtain ⟨P,a,b,c,d⟩ := z
  exact ⟨P,a,b,fun X hx => (c _ hx).trans e,d⟩

end

/-! A word close to the identity on the capturing space is close on every almost fixed small subspace. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {D : Finset (Rot E)} {r : ℕ}

theorem simultaneous (cap : Captures D id r η δ Q) (d : 0 ≤ δ) (e : 0 ≤ σ)
    (rank : finrank ℝ P ≤ r) (fix : Fixed D id P.starProjection η)
    (near : ∀ v ∈ Q, ‖X v-v‖ ≤ σ*‖v‖) (v : E) (hv : v ∈ P) :
    ‖X v-v‖ ≤ (σ+2*δ)*‖v‖ := by
  have u := (near _ (show Q.starProjection v ∈ Q from
    (Q.orthogonalProjectionOnto v).prop)).trans
      (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le v) e)
  have z := cap.dual rank fix hv d
  have f := norm_sub_le (X (Qᗮ.starProjection v)) (Qᗮ.starProjection v)
  rw [LinearIsometryEquiv.norm_map] at f
  have a : X v-v = (X (Q.starProjection v)-Q.starProjection v) +
      (X (Qᗮ.starProjection v)-Qᗮ.starProjection v) := by
    rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal]
  rw [a]
  refine (norm_add_le _ _).trans ?_
  linarith only [u,z,f]

theorem small_fixed (hard : Rigid D (fun U => op U) r ρ) (tol : η ≤ ρ)
    (small : 2*finrank ℝ P ≤ finrank ℝ E)
    (fix : Fixed D id P.starProjection η) : finrank ℝ P ≤ r := by
  have a := hard P (fun _ hi => (fix _ hi).trans tol)
  have b := P.finrank_add_finrank_orthogonal
  omega

end

/-! Uniform displacement bound for the common family. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut

theorem Chosen.probe :
    st.frames.track h ≤ ρ ∧
    ((duration_p t w 18:ℝ)^6)⁻¹ + 2*((tower t 26638940)⁻¹+(tower t 26638940)⁻¹)
      ≤ 5*(tower t 26638940)⁻¹ := by
  have z := st.index
  have low : tower t 26638940 ≤ (duration_p t w 18:ℝ) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  have a : 1 ≤ (duration_p t w 18:ℝ) := (tower_one _ _).trans low
  have b := le_self_pow₀ a (by decide : 6 ≠ (0:ℕ))
  have c := one_div_le_one_div_of_le (tower_pos _ _) (low.trans b)
  rw [one_div,one_div] at c
  exact ⟨by linarith only [cut.time.1,cut.limits.2.2,st.frames.ep _ cut.stage],
    by linarith only [c]⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
