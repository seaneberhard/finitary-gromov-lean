/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRankMotion

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A rank increment small for all subsequent affordable restrictions and all admissible field projections. -/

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

def Allowed (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b : ℕ) (θ : ℕ → ℝ) (i : ℕ) (a : Finset I × Submodule ℝ E) :=
  Shrink s a.1 (2^(i*b)) ∧ finrank ℝ a.2 ≤ r ∧
    forbidden J K a.2 = a.2 ∧ Fixed (relatives a.1 B) id a.2.starProjection (θ i)

structure WindowAt (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (r b N : ℕ) (θ : ℕ → ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) : Prop where
  step : i < N
  sub : Shrink s u (2^(i*b))
  rank : finrank ℝ P ≤ r
  field : forbidden J K P = P
  fixed : Fixed (relatives u B) id P.starProjection (θ i)
  next : ∀ v, Shrink u v (2^b) → ∀ C : Submodule ℝ E,
    finrank ℝ C ≤ r → forbidden J K C = C →
      Fixed (relatives v B) id C.starProjection (θ (i+1)) →
        ∀ j, finrank ℝ P + j ≤ finrank ℝ C → N*j ≤ r

theorem select_window (ne : s.Nonempty) (np : 0 < N) (pos : 0 ≤ θ 0) :
    ∃ (i : ℕ) (u : Finset I) (P : Submodule ℝ E), WindowAt s B J K r b N θ i u P := by
  have seed : Allowed s B J K r b θ 0 (s,⊥) := by
    refine ⟨stay ne _,by simp,?_,?_⟩
    · change forbidden J K (⊥ : Submodule ℝ E) = ⊥
      simp [forbidden]
    · intro X _
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      exact pos
  obtain ⟨i,h,⟨u,P⟩,⟨a,k,f,g⟩,z⟩ :=
    rank_increment (Allowed s B J K r b θ) (fun y => finrank ℝ y.2)
      r N np (fun _ _ _ y => y.2.1) ⟨_,seed⟩
  refine ⟨i,u,P,h,a,k,f,g,?_⟩
  intro v sub C rk field fixed
  exact z (v,C) ⟨by rw [Nat.succ_mul]; exact add_cost a sub,rk,field,fixed⟩

end

/-! One nearly fixed field space works for all later tests on a further family. It contains the initially chosen space exactly. -/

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

structure Extension (J K : E →L[ℝ] E) (D : Finset (Rot E)) (P C : Submodule ℝ E)
    (r N : ℕ) (η σ δ : ℝ) : Prop where
  le : P ≤ C
  rank : finrank ℝ C ≤ r
  added : N*finrank ℝ (extra P C) ≤ r
  field : forbidden J K C = C
  fixed : Fixed D id C.starProjection σ
  cap : Captures D id r η δ C

theorem WindowAt.capture (a : WindowAt s B J K r b N θ i u P)
    (cut : Shrink u v (2^b)) (jk : ScalarList J K)
    (left : Central s B J) (right : Central s B K)
    (hard : Rigid (relatives v B) (fun U => op U) r ρ) (size : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ η) (low : θ i ≤ η) (high : 9*((m:ℝ)^30*η) ≤ θ (i+1))
    (upper : θ (i+1) ≤ ρ) :
    ∃ C, Extension J K (relatives v B) P C r N η (θ (i+1))
      (3*((m:ℝ)⁻¹+(m:ℝ)⁻¹)) := by
  have one : 1 ≤ (m:ℝ) := by linarith
  have p := a.sub.1
  have l : Central v B J := fun _ h => left _ (p (cut.1 h))
  have k : Central v B K := fun _ h => right _ (p (cut.1 h))
  have e : η ≤ (m:ℝ)^30*η := le_mul_of_one_le_left ep (one_le_pow₀ one)
  have g : (m:ℝ)^30*η ≤ θ (i+1) := by linarith
  obtain ⟨Q,rk,f,fix,cap⟩ := field_capture jk (fun _ x => central_rel l x)
    (fun _ x => central_rel k x) hard size big dim ep (g.trans upper)
  have fp : Fixed (relatives v B) id P.starProjection η :=
    fun _ x => (a.fixed _ (rel_sub cut.1 x)).trans low
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  have near := contained cap (by positivity) (by linarith only [num]) a.rank fp
  have mn := near.merge_rank.trans rk
  have field := merge_field jk a.field f
  have fixed : Fixed (relatives v B) id (mergeSpace P Q).starProjection (θ (i+1)) :=
    fun _ x => (near.merge_fixed (ep.trans e) (fun _ y => (fp _ y).trans e) fix _ x).trans high
  refine ⟨mergeSpace P Q,le_sup_left,mn,?_,field,fixed,near.merge_capture cap⟩
  apply a.next v cut _ mn field fixed
  exact (finrank_add_inf_finrank_orthogonal (show P ≤ mergeSpace P Q from le_sup_left)).le

end

/-! All almost invariant subspaces of the complementary space have a much smaller dimension bound. -/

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

omit [DecidableEq (Rot E)] in
theorem Extension.residual_rank (z : Extension J K D P C r N η σ δ)
    (lo : 0 ≤ δ) (tiny : δ ≤ 1/4) (sub : T ≤ Pᗮ)
    (rank : finrank ℝ T ≤ r) (fix : Fixed D id T.starProjection η) :
    N*finrank ℝ T ≤ r := by
  have u : AlmostIn P C δ := by
    refine ⟨lo,tiny,?_,?_⟩
    · intro x hx
      rw [proj_zero (z.le hx),norm_zero]
      exact mul_nonneg lo (norm_nonneg _)
    intro x hx
    rw [perp_zero (orthogonal_le z.le hx),norm_zero]
    exact mul_nonneg lo (norm_nonneg _)
  have w := u.rank_sum (contained z.cap lo tiny rank fix) sub
  have f : finrank ℝ P + finrank ℝ (extra P C) = finrank ℝ C :=
    finrank_add_inf_finrank_orthogonal z.le
  exact (Nat.mul_le_mul_left N (by omega : finrank ℝ T ≤ finrank ℝ (extra P C))).trans z.added

end

/-! A finite rank schedule for the scalar block. The logarithmic error growth is smaller than one full tolerance step. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {i t d : ℕ}

def rankStep (t : ℕ) := tower t 100000

def rankTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  η * (tower t 26268770)^k * (rankStep t ^ 32)^i

theorem rank_width (a : 120000000 ≤ t) :
    80000 ≤ rankStep t ∧ ((t^71300000:ℕ):ℝ) ≤ rankStep t ∧
    (rankStep t ^ 32)^(t^26050000) ≤ tower t 26268770 := by
  have b : 6000001 ≤ t := by omega
  have p : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,?_⟩
  · have e : t^71300000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold rankStep tower
    exact_mod_cast e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p (by decide : 2 ≤ (100000:ℕ))))
  unfold rankStep tower
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (by omega : 32 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

theorem rank_range (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i ≤ t^26050000) :
    η*(tower t 26268770)^k ≤ rankTime t k η i ∧
      rankTime t k η i ≤ η*(tower t 26268770)^(k+1) := by
  have p := tower_one t 100000
  have m := mul_nonneg ep (pow_nonneg (tower_pos t 26268770).le k)
  refine ⟨le_mul_of_one_le_right m (one_le_pow₀ (one_le_pow₀ p)),?_⟩
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (one_le_pow₀ p) fit).trans
    (rank_width a).2.2) m

end

/-! Parameter bounds for each rank step and both types of label restrictions. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_adjacent (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i < t^26050000)
    (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    rankTime t k η i ≤ rankStep t * rankTime t k η i ∧
    9*(rankStep t ^ 30*(rankStep t * rankTime t k η i)) ≤ rankTime t k η (i+1) ∧
    rankTime t k η (i+1) ≤ η*tower t 26278770 := by
  have p := (rank_width a).1
  have q : 0 ≤ rankTime t k η i := by
    unfold rankTime
    have := tower_pos t 26268770
    positivity
  refine ⟨q,le_mul_of_one_le_left q (by linarith),?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right (show 9 ≤ rankStep t by linarith)
      (show 0 ≤ rankStep t ^ 30*(rankStep t * rankTime t k η i) by positivity)
    refine z.trans_eq ?_
    simp only [rankTime,pow_succ _ i]
    ring
  exact (rank_range a ep fit).2.trans
    (mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) ep)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_labels (tp : 0 < t) (cap : b ≤ t^71542700) (fit : i ≤ t^26050000) :
    i*b ≤ t^97592800 :=
  (Nat.mul_le_mul fit cap).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem FieldData.room (z : FieldData t p s B J K η) :
    0 < t ∧ 0 < η ∧ 5*t^70405000 ≤ finrank ℝ E ∧ (finrank ℝ E:ℝ) ≤ rankStep t := by
  have a := z.big
  have b : 0 < t := by omega
  refine ⟨b,(inv_pos.mpr (tower_pos _ _)).trans_le z.low,?_,
    (Nat.cast_le.mpr z.dim).trans (rank_width a).2.1⟩
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans z.high.le))

end

/-! Choosing a stable subspace with or without a change of labels. -/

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

abbrev Selected (t k b : ℕ) (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) :=
  WindowAt s B J K (t^70405000) b (t^26050000) (rankTime t k η) i u P

theorem FieldData.rank_choice (z : FieldData t p s B J K η) (k b : ℕ) :
    ∃ i u P, Selected t k b s B J K η i u P := by
  have h := z.room.1
  have d := z.room.2.1
  have c := tower_pos t 26268770
  apply select_window z.ne (by positivity)
  unfold rankTime
  rw [pow_zero]
  positivity

theorem FieldData.rank_fixed (z : FieldData t p s B J K η) (k : ℕ) :
    ∃ i P, Selected t k 0 s B J K η i s P := by
  obtain ⟨i,u,P,a⟩ := z.rank_choice k 0
  have c := a.sub.2.2
  rw [mul_zero,pow_zero,one_mul] at c
  have r := eq_of_subset_of_card_le a.sub.1 c
  subst u
  exact ⟨i,P,a⟩

theorem Selected.keep (d : Selected t k b s B J K η i u P)
    (tp : 0 < t) (cap : b ≤ t^71542700) (sub : Shrink u v (2^b)) :
    Shrink s v (2^(t^97592800)) := by
  have g := add_cost d.sub sub
  rw [← Nat.succ_mul] at g
  exact raise_cost g (rank_labels tp cap d.step)

end

/-! Extending a chosen field projection on every affordable subfamily. -/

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

def localError (t : ℕ) := 3*((rankStep t)⁻¹+(rankStep t)⁻¹)

theorem Selected.extension (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^70405000) (t^26050000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have y := d.capture sub z.units z.left z.right (z.rigid _ (d.keep tp cap sub)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) l (by rw [x]; exact h) r
  rw [x] at y
  exact y

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem local_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ localError t ≤ 1/4 := by
  have a := (rank_width big).1
  have b := inv_small a (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at b
  unfold localError
  exact ⟨by positivity,by linarith only [b]⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem extra_count (tp : 0 < t) (h : t^26050000*n ≤ t^70405000) :
    n ≤ t^44355000 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp 26050000)
  rw [← pow_add]
  exact h

end

/-! The selected space adds at most t^44355000 directions after a restriction, even for real tests. -/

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

theorem Selected.additional (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^70405000) (t^26050000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) ∧
      finrank ℝ C ≤ finrank ℝ P + t^44355000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  have x := extra_count z.room.1 c.added
  exact ⟨C,c,(finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left x _)⟩

theorem Selected.small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (rankStep t*rankTime t k η i)) :
    finrank ℝ T ≤ t^44355000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  obtain ⟨a,f⟩ := local_small z.big
  obtain ⟨tp,ep,_,_⟩ := z.room
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have w := (rank_width z.big).1
  have x := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 26278770 := by
    linarith only [x,l,g,h,r]
  have e := small_fixed (z.rigid _ (d.keep tp cap sub)) fee half fix
  exact extra_count tp (c.residual_rank a f orth e fix)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
