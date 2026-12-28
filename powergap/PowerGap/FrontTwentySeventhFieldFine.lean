/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhCommonScale

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! One separated family for all nearly fixed exceptional spaces, including spaces chosen after the family. -/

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

theorem Chosen.simultaneous (u : Shrink v₁ v₂ (2^(t^97592800))) (small : k+30 ≤ t) :
    let p := duration_p t w 18
    let c := tower t 26268770
    let D := relatives v₂ D₁
    ∃ (P : Submodule ℝ E') (T : Finset (Rot E')), finrank ℝ P ≤ t^70405000 ∧
      forbidden J₁ K₁ P = P ∧
      Fixed D id P.starProjection (st.frames.track h*c^(k+30)) ∧
      Captures D id (t^70405000) (st.frames.track h*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E', 2*finrank ℝ Q ≤ finrank ℝ E' →
        Fixed D id Q.starProjection (st.frames.track h*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖ := by
  obtain ⟨P,rk,m,fix,g⟩ := cut.capture u small
  have reserve := cut.reserve small
  obtain ⟨T,e,d,n,a⟩ := cut.quiet u
    (rk.trans (Nat.pow_le_pow_right st.powers.2.1 (by decide)))
    (fun _ hi => (fix _ hi).trans reserve)
  refine ⟨P,T,rk,m,fix,g,e,d,n,a,?_⟩
  intro Q low f X hx v hv
  have r := small_fixed (cut.rigid u) ((cut.reserve (by omega : k ≤ t)).trans cut.limits.2.2) low f
  have pos := tower_pos t 26268770
  exact (Front.TwentySeventh.simultaneous g (by positivity) (by positivity) r f (a _ hx) v hv).trans
    (mul_le_mul_of_nonneg_right cut.probe.2 (norm_nonneg _))

end

/-! The two fixed isometries compose, so every relative field letter lifts with linear error. -/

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

theorem Chosen.track_all (u : v₂ ⊆ v₁) :
    Tracks v₂ (fun i => (i:Rot F)) D₁ (L.comp M) (R.comp N) (2*st.frames.track h) := by
  intro i hi v
  have a := st.link i (cut.sub (u hi)) (M v)
  rw [M.norm_map] at a
  have b : ‖R (B₀ i (M v))-R (N (D₁ i v))‖ ≤ st.frames.track h*‖v‖ := by
    rw [← map_sub,R.norm_map]
    exact cut.track _ (u hi) v
  exact (norm_sub_le_norm_sub_add_norm_sub _ (R (B₀ i (M v))) _).trans
    ((add_le_add a b).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [cut.time.2.1]) (norm_nonneg _)))

variable [DecidableEq (Rot E')]

theorem Chosen.lifted (u : v₂ ⊆ v₁) :
    Admits (L.comp M) (relatives v₂ D₁) G 2 (4*st.frames.track h) := by
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  have base (x : ↥G) : (x:Rot F) ∈ (symmetric G)^1 := by
    rw [pow_one]
    exact mem_insert_of_mem (mem_union_left _ x.2)
  refine ⟨(i:Rot F)⁻¹ * j,?_,?_⟩
  · rw [show (2:ℕ) = 1+1 by decide,pow_add]
    exact mul_mem_mul (shadow_inv (base i)) (base j)
  rw [show 4*st.frames.track h = 2*(2*st.frames.track h) by ring]
  exact track_pair (cut.track_all u) hi hj

end

/-! Error and lift budgets for a long product of words in the field alphabet. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a b z : ℝ}

theorem long_limits (big : 80000 ≤ a) (lt : a ≤ b) (bd : b^2 ≤ z)
    (probe : b⁻¹ ≤ η) (cost : (k:ℝ)*η*a ≤ 1) :
    (k:ℝ)*2 ≤ z ∧ (k:ℝ)*(4*η)+(z^100)⁻¹ ≤ 5*a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have two : 2 ≤ b := by linarith
  have m : 0 < b := by linarith
  have n : 1 ≤ b := by linarith
  have f := one_le_pow₀ (n:=2) n
  have zi := (lt.trans ((le_self_pow₀ n (by decide : 2 ≠ (0:ℕ))).trans bd))
  have p := inv_pos.mpr m
  have d := le_trans p.le probe
  have x := (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) d) one).trans cost
  have y : (k:ℝ) ≤ b := by
    have u := (mul_le_mul_of_nonneg_left probe (Nat.cast_nonneg k)).trans x
    rw [← div_eq_mul_inv,div_le_iff₀ m,one_mul] at u
    exact u
  have t : (k:ℝ)*η ≤ a⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < a)]
    exact cost
  have w := one_div_le_one_div_of_le (by linarith : 0 < a)
    (zi.trans (le_self_pow₀ (f.trans bd) (by decide : 100 ≠ (0:ℕ))))
  rw [one_div,one_div] at w
  refine ⟨?_,by linarith only [t,w]⟩
  exact (mul_le_mul y two (by norm_num) m.le).trans ((sq b).symm.le.trans bd)

end

/-! A single field word budget allowing both constrained words and long averaging products. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a : ℝ}

def reachField (η a : ℝ) : ℕ := ⌊(η*a^2)⁻¹⌋₊

theorem reach_lower (d : 0 < η) (ap : 0 < a) (le : a ≤ (p:ℝ))
    (big : 1 ≤ (p:ℝ)) (low : η ≤ ((p:ℝ)^24)⁻¹) : p^4 ≤ reachField η a := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (p:ℝ)^4*(((p:ℝ)^24)⁻¹*(p:ℝ)^2) := by gcongr
    _ = (p:ℝ)^6/((p:ℝ)^24) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (pow_pos (ap.trans_le le) _)).mpr
      (pow_le_pow_right₀ big (by decide))

theorem reach_cost (d : 0 < η) (ap : 0 < a) (le : (q:ℝ) ≤ a) :
    ((q*reachField η a:ℕ):ℝ)*η*a ≤ 1 := by
  have pos : 0 < η*a^2 := by positivity
  have u := Nat.floor_le (inv_pos.mpr pos).le
  rw [Nat.cast_mul]
  calc
    _ ≤ a*(η*a^2)⁻¹*η*a := by unfold reachField; gcongr
    _ = (η*a^2)⁻¹ * (η*a^2) := by ring
    _ = 1 := inv_mul_cancel₀ pos.ne'

end

/-! An explicit length at which both kinds of words fit and every long product has a lift. -/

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

def reach (st : Stage t w G W s₀ B₀ L R δ ρ) (h : ℕ) :=
  reachField (st.frames.track h) (tower t 26268770)

theorem Chosen.long :
    (duration_p t w 18)^4 ≤ reach st h := by
  have z := st.index
  apply reach_lower cut.time.1 (tower_pos _ _)
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact le_trans (by norm_num) st.powers.2.2.1
  · exact cut.probe.1.trans st.top

theorem Chosen.long_fit (le : (q:ℝ) ≤ tower t 26268770) :
    (q*reach st h)*2 ≤ 2^(t^27187999) ∧
    ((q*reach st h:ℕ):ℝ)*(4*st.frames.track h)+(tower t 27187999 ^ 100)⁻¹ ≤
      5*(tower t 26268770)⁻¹ := by
  have a := st.powers.1
  have k : ((q*reach st h:ℕ):ℝ)*st.frames.track h*tower t 26268770 ≤ 1 :=
    reach_cost cut.time.1 (tower_pos _ _) le
  obtain ⟨b,d⟩ := long_limits (tower_big a 26268770 (by decide))
    (tower_mono (a:=26268770) (b:=27187998) a (by decide)) (tower_raise (k:=27187998) (j:=27187999) a (by decide) (by omega))
    (st.base.trans cut.time.2.1) k
  refine ⟨?_,d⟩
  unfold tower at b
  exact_mod_cast b

end

/-! A fine cover of long products on the scalar block, with no separation assumed after compression. -/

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

variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.fine (u : v₂ ⊆ v₁) (le : (q:ℝ) ≤ tower t 26268770) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^124000000) ∧
      ∀ X ∈ (relatives v₂ D₁)^(q*reach st h), ∃ A ∈ C,
        ‖op X-A‖ ≤ 5*(tower t 26268770)⁻¹ := by
  classical
  obtain ⟨l,b⟩ := cut.long_fit le
  have d := cut.time.1
  have a := projected st.full (cut.lifted u) (by positivity) l
  have f : relatives v₂ D₁ ⊆ symmetric (relatives v₂ D₁) :=
    fun _ m => mem_insert_of_mem (mem_union_left _ m)
  refine ⟨W.image (compress (L.comp M)),card_image_le.trans st.num,?_⟩
  intro X hx
  obtain ⟨A,m,z⟩ := a X (pow_subset_pow_left f hx)
  rw [Nat.cast_pow,Nat.cast_ofNat] at z
  exact ⟨_,mem_image_of_mem _ m,z.trans b⟩

theorem Chosen.long_cover (u : v₂ ⊆ v₁) (ne : v₂.Nonempty)
    {Z : Finset (Rot E')} (sub : Z ⊆ (relatives v₂ D₁)^(reach st h))
    (le : (q:ℝ) ≤ tower t 26268770) :
    ∃ C : Finset (E' →L[ℝ] E'), C.card ≤ 2^(t^124000000) ∧
      LongCover Z C q (5*(tower t 26268770)⁻¹) := by
  have g := sym_sub (W:=relatives v₂ D₁) (D:=Z) (a:=reach st h)
    (by rw [relative_symmetric ne]; exact sub)
  rw [relative_symmetric ne] at g
  obtain ⟨C,a,b⟩ := cut.fine u le
  rw [Nat.mul_comm, pow_mul] at b
  exact ⟨C,a,fun _ hx => b _ (pow_subset_pow_left g hx)⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
