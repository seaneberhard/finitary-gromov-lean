/- Exact containment of an already captured space. This applies
   to the common subspace returned by Front.field_capture.
   Apache-2.0. -/
module
public import PowerGap.FrontCapture
public import PowerGap.BeyondSelection

@[expose] public noncomputable section
namespace Growth.ExactNesting
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace
set_option maxHeartbeats 280000

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P H : Submodule ℝ E} {s : Finset I} {U : I → Rot E}
  {δ ε ζ : ℝ} {r : ℕ}

def extra (P H : Submodule ℝ E) := H ⊓ Pᗮ
def join (P H : Submodule ℝ E) := P ⊔ extra P H

def Close (P H : Submodule ℝ E) (δ : ℝ) :=
  ∀ y ∈ Hᗮ, ‖P.starProjection y‖ ≤ δ*‖y‖

theorem complementary (P H : Submodule ℝ E) :
    (extra P H)ᗮ = P ⊔ Hᗮ := by
  rw [← (orthogonal_orthogonal (P ⊔ Hᗮ)),← inf_orthogonal,orthogonal_orthogonal,
    extra,inf_comm]

theorem split {x : E} (h : x ∈ join P H) :
    Pᗮ.starProjection x ∈ H := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  have y : Pᗮ.starProjection a = 0 := by
    rwa [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  rw [map_add,y,zero_add,starProjection_eq_self_iff.mpr hb.2]
  exact hb.1

omit [FiniteDimensional ℝ E] in
theorem ortho {y : E} (h : y ∈ (join P H)ᗮ) :
    y ∈ Pᗮ ∧ y ∈ (extra P H)ᗮ := by
  rw [join,← inf_orthogonal] at h
  exact h

theorem decompose {y : E} (h : y ∈ (join P H)ᗮ) (p : Close P H δ)
    (pos : 0 ≤ δ) (u : δ ≤ 1/4) :
    ∃ x ∈ P, ∃ z ∈ Hᗮ, y = x+z ∧ ‖z‖ ≤ 2*‖y‖ ∧ ‖x‖ ≤ 2*δ*‖y‖ := by
  obtain ⟨a,b⟩ := ortho h
  rw [complementary] at b
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp b
  have q := (starProjection_apply_eq_zero_iff _).mpr a
  rw [map_add,starProjection_eq_self_iff.mpr hx] at q
  have e : ‖x‖ ≤ δ*‖z‖ := by
    rw [eq_neg_of_add_eq_zero_left q,norm_neg]
    exact p _ hz
  have t := norm_sub_norm_le z (-x)
  rw [sub_neg_eq_add,add_comm z,norm_neg] at t
  have w : ‖z‖ ≤ 2*‖x+z‖ := by
    linarith only [t,e,mul_le_mul_of_nonneg_right u (norm_nonneg z),norm_nonneg z]
  refine ⟨x,hx,z,hz,rfl,w,e.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left w pos]


theorem disj (p : Close P H δ) (u : δ ≤ 1/4) :
    Disjoint (join P H) Hᗮ := by
  rw [Submodule.disjoint_def]
  intro x h t
  obtain ⟨a,w,b,y,rfl⟩ := Submodule.mem_sup.mp h
  have f := t b y.1
  rw [inner_add_right,real_inner_comm a b,y.2 a w,zero_add,inner_self_eq_zero] at f
  subst b
  rw [add_zero] at t ⊢
  have c := p _ t
  rw [starProjection_eq_self_iff.mpr w] at c
  exact norm_le_zero_iff.mp (by linarith only [c,mul_le_mul_of_nonneg_right u (norm_nonneg a)])

theorem size (p : Close P H δ) (u : δ ≤ 1/4) :
    finrank ℝ (join P H) ≤ finrank ℝ H := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (join P H) Hᗮ
  rw [(disj p u).eq_bot,finrank_bot,add_zero] at a
  have d := H.finrank_add_finrank_orthogonal
  have w := (join P H ⊔ Hᗮ).finrank_le
  omega

theorem capture (h : Captures s U r ε δ H) (p : Close P H δ)
    (pos : 0 ≤ δ) (u : δ ≤ 1/4) : Captures s U r ε (4*δ) (join P H) := by
  intro V k a y w m
  obtain ⟨x,_,z,b,rfl,v,c⟩ := decompose w p pos u
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add ((V.norm_starProjection_apply_le _).trans c) (h.unit k a b)).trans
    (by rw [m] at v ⊢; linarith only [mul_le_mul_of_nonneg_left v pos])


variable {T : E →L[ℝ] E} {B : E → E → ℝ}

def Cross (P : Submodule ℝ E) (B : E → E → ℝ) (ε : ℝ) :=
  ∀ x ∈ P, ∀ y ∈ Pᗮ, |B x y| ≤ ε*‖x‖*‖y‖

theorem check (p : Close P H δ) (pos : 0 ≤ δ) (u : δ ≤ 1/4)
    (left : ∀ x y z, B (x+y) z = B x z + B y z)
    (right : ∀ x y z, B x (y+z) = B x y + B x z)
    (hp : Cross P B ε) (hp' : Cross P (fun x y => B y x) ε) (hh : Cross H B ζ) (e : 0 ≤ ε) (z : 0 ≤ ζ) :
    Cross (join P H) B (2*ε+2*ζ) := by
  intro x hx y hy
  obtain ⟨a,w,b,m,f,v,g⟩ := decompose hy p pos u
  have c : ‖a‖ ≤ ‖y‖ := g.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have q := hp _ (P.starProjection_apply_mem x) _ (ortho hy).1
  have l : |B (P.starProjection x) y| ≤ ε*‖x‖*‖y‖ := by
    refine q.trans ?_
    gcongr
    exact P.norm_starProjection_apply_le _
  have j := hp' a w _ (Pᗮ.starProjection_apply_mem x)
  have k := hh _ (split hx) b m
  have d : |B (Pᗮ.starProjection x) b| ≤ ζ*‖x‖*(2*‖y‖) := by
    refine k.trans ?_
    gcongr
    exact Pᗮ.norm_starProjection_apply_le _
  have j' : |B (Pᗮ.starProjection x) a| ≤ ε*‖y‖*‖x‖ := by
    refine j.trans ?_
    gcongr
    exact Pᗮ.norm_starProjection_apply_le _
  have t : B x y = B (P.starProjection x) y +
      (B (Pᗮ.starProjection x) a + B (Pᗮ.starProjection x) b) := by
    rw [← right,← f,← left,starProjection_add_starProjection_orthogonal]
  rw [t]
  refine (abs_add_le _ _).trans ((add_le_add l ((abs_add_le _ _).trans
    (add_le_add j' d))).trans ?_)
  exact le_of_eq (by ring)

theorem error (h : ‖P.starProjection*T-T*P.starProjection‖ ≤ ε) (x y : E) :
    |⟪T x,P.starProjection y⟫ - ⟪T (P.starProjection x),y⟫| ≤ ε*‖x‖*‖y‖ := by
  have a := (ContinuousLinearMap.le_opNorm (P.starProjection*T-T*P.starProjection) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← inner_starProjection_left_eq_right,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem blocks (h : ‖P.starProjection*T-T*P.starProjection‖ ≤ ε) :
    Cross P (fun x y => ⟪T x,y⟫) ε ∧ Cross P (fun x y => ⟪T y,x⟫) ε := by
  constructor
  · intro x hx y hy
    have f := error h x y
    rwa [(starProjection_apply_eq_zero_iff _).mpr hy,starProjection_eq_self_iff.mpr hx,
      inner_zero_right,zero_sub,abs_neg] at f
  · intro x hx y hy
    have f := error h y x
    rwa [(starProjection_apply_eq_zero_iff _).mpr hy,starProjection_eq_self_iff.mpr hx,
      map_zero,inner_zero_left,sub_zero,mul_right_comm] at f


theorem commute (f : Cross P (fun x y => ⟪T x,y⟫) ε)
    (g : Cross P (fun x y => ⟪T y,x⟫) ε) (e : 0 ≤ ε) :
    ‖P.starProjection*T-T*P.starProjection‖ ≤ 2*ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let y := (P.starProjection*T-T*P.starProjection) x
  have u := f _ (P.starProjection_apply_mem x) _ (Pᗮ.starProjection_apply_mem y)
  have v := g _ (P.starProjection_apply_mem y) _ (Pᗮ.starProjection_apply_mem x)
  have l : |⟪T (P.starProjection x),Pᗮ.starProjection y⟫| ≤ ε*‖x‖*‖y‖ :=
    u.trans (mul_le_mul (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) e)
      (Pᗮ.norm_starProjection_apply_le _) (norm_nonneg _) (by positivity))
  have k : |⟪T (Pᗮ.starProjection x),P.starProjection y⟫| ≤ ε*‖y‖*‖x‖ :=
    v.trans (mul_le_mul (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) e)
      (Pᗮ.norm_starProjection_apply_le _) (norm_nonneg _) (by positivity))
  have z : ‖y‖^2 = ⟪T (Pᗮ.starProjection x),P.starProjection y⟫ -
      ⟪T (P.starProjection x),Pᗮ.starProjection y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪P.starProjection (T x) - T (P.starProjection x),y⟫ = _
    rw [inner_sub_left,inner_starProjection_left_eq_right,starProjection_orthogonal_val,
      starProjection_orthogonal_val,map_sub,inner_sub_left,inner_sub_right]
    ring
  change ‖y‖ ≤ 2*ε*‖x‖
  by_cases n : y = 0
  · rw [n,norm_zero];positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr n)
  rw [← sq,z]
  linarith only [(le_abs_self _).trans k,(neg_le_abs _).trans l]

theorem bounded (p : Close P H δ) (pos : 0 ≤ δ) (u : δ ≤ 1/4)
    (h : ‖P.starProjection*T-T*P.starProjection‖ ≤ ε)
    (v : ‖H.starProjection*T-T*H.starProjection‖ ≤ ζ) :
    ‖(join P H).starProjection*T-T*(join P H).starProjection‖ ≤ 4*(ε+ζ) := by
  have e := (norm_nonneg _).trans h
  have z := (norm_nonneg _).trans v
  obtain ⟨a,b⟩ := blocks h
  obtain ⟨c,d⟩ := blocks v
  rw [show 4*(ε+ζ) = 2*(2*ε+2*ζ) by ring]
  apply commute _ _ (by positivity)
  · exact check p pos u (by intros;rw [map_add,inner_add_left])
      (by intros;rw [inner_add_right]) a b c e z
  · exact check p pos u (by intros;rw [inner_add_right])
      (by intros;rw [map_add,inner_add_left]) b a d e z

theorem nested (p : Captures s U r ε δ H) (pos : 0 ≤ δ) (u : δ ≤ 1/4)
    (x : finrank ℝ P ≤ r) (v : finrank ℝ H ≤ r) (a : Fixed s U P.starProjection ε)
    (b : Fixed s U H.starProjection ζ) :
    P ≤ join P H ∧ finrank ℝ (join P H) ≤ r ∧
    Fixed s U (join P H).starProjection (4*(ε+ζ)) ∧
    Captures s U r ε (4*δ) (join P H) := by
  have c : Close P H δ := fun _ t => p.unit x a t
  exact ⟨le_sup_left,(size c u).trans v,fun i k =>
    bounded c pos u (a i k) (b i k),capture p c pos u⟩

variable {J K : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem restrict_field (hp : forbidden J K P = P) {x : E} (u : x ∈ P) :
    J x ∈ P ∧ K x ∈ P := by
  have j : P.map J.toLinearMap ≤ P := (le_trans le_sup_right le_sup_left).trans_eq hp
  have k : P.map K.toLinearMap ≤ P := (le_trans le_sup_left le_sup_right).trans_eq hp
  exact ⟨j ⟨x,u,rfl⟩,k ⟨x,u,rfl⟩⟩

theorem compatible (jk : ScalarList J K) (hp : forbidden J K P = P)
    (hh : forbidden J K H = H) : forbidden J K (join P H) = join P H := by
  have a {x : E} (u : x ∈ Pᗮ) : J x ∈ Pᗮ ∧ K x ∈ Pᗮ := by
    have v : x ∈ (forbidden J K P)ᗮ := by rwa [hp]
    have f := fieldLine_le.mp (field_free jk v)
    exact ⟨f.2.1,f.2.2.1⟩
  have b {x : E} (u : x ∈ join P H) : J x ∈ join P H ∧ K x ∈ join P H := by
    obtain ⟨y,i,z,w,rfl⟩ := Submodule.mem_sup.mp u
    obtain ⟨j,k⟩ := restrict_field hp i
    obtain ⟨j',k'⟩ := restrict_field hh w.1
    obtain ⟨j'',k''⟩ := a w.2
    rw [map_add,map_add]
    exact ⟨Submodule.add_mem_sup j (show J z ∈ extra P H from ⟨j',j''⟩),
      Submodule.add_mem_sup k (show K z ∈ extra P H from ⟨k',k''⟩)⟩
  refine le_antisymm (sup_le (sup_le le_rfl ?_) (sup_le ?_ ?_))
    (le_trans le_sup_left le_sup_left)
  · rintro _ ⟨x,w,rfl⟩;exact (b w).1
  · rintro _ ⟨x,w,rfl⟩;exact (b w).2
  · rintro _ ⟨x,w,rfl⟩;exact (b (b w).2).1

theorem field {D : Finset (Rot E)} {m : ℕ}
    (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r ζ) (rank : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ ε) (small : (m:ℝ)^30*ε ≤ ζ)
    (hp : forbidden J K P = P) (rp : finrank ℝ P ≤ r) (fp : Fixed D id P.starProjection ε) :
    ∃ Q : Submodule ℝ E, P ≤ Q ∧ finrank ℝ Q ≤ r ∧ forbidden J K Q = Q ∧
      Fixed D id Q.starProjection (4*(ε+(m:ℝ)^30*ε)) ∧
      Captures D id r ε (4*((m:ℝ)⁻¹+(m:ℝ)⁻¹)) Q := by
  obtain ⟨H,v,w,b,h⟩ := Front.field_capture jk cj ck hard rank big dim ep small
  have mpos : 0 < (m:ℝ) := by linarith
  have n : (m:ℝ)⁻¹ ≤ 1/8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨a,c,d,f⟩ := nested h (by positivity) (by linarith) rp v fp b
  exact ⟨join P H,a,c,compatible jk hp w,d,f⟩

end Growth.ExactNesting
end


/- A rank bound simultaneously on all admissible restrictions.
   The two applications of nested capture give the projections
   needed before and after a change of frame. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RankStage
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace
set_option maxHeartbeats 355000

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P H Q : Submodule ℝ E} {D : Finset (Rot E)}
  {δ ε ζ : ℝ} {r m n k i : ℕ} {J K : E →L[ℝ] E}
  {F : Finset I → Finset (Rot E)} {l s t : Finset I}

theorem increase (h : P ≤ Q) (v : H ≤ Pᗮ)
    (cap : Captures D id r ε δ Q) (b : δ < 1)
    (sz : finrank ℝ H ≤ r) (f : Fixed D id H.starProjection ε) :
    finrank ℝ P + finrank ℝ H ≤ finrank ℝ Q := by
  have x : Disjoint (P ⊔ H) Qᗮ := by
    rw [Submodule.disjoint_def]
    intro y a c
    have u : y ∈ Pᗮ := orthogonal_le h c
    obtain ⟨z,w,t,g,rfl⟩ := Submodule.mem_sup.mp a
    have j : z ∈ Pᗮ := by simpa using Pᗮ.sub_mem u (v g)
    have z₀ : z = 0 := inner_self_eq_zero.mp (j z w)
    subst z
    rw [zero_add] at c ⊢
    have p := cap.unit sz f c
    rw [starProjection_eq_self_iff.mpr g] at p
    by_contra o
    exact p.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr o) b)
  have j : Disjoint P H := by
    rw [Submodule.disjoint_def]
    exact fun z a c => inner_self_eq_zero.mp (v c z a)
  have t := Submodule.finrank_sup_add_finrank_inf_eq (P ⊔ H) Qᗮ
  have z := Submodule.finrank_sup_add_finrank_inf_eq P H
  rw [x.eq_bot,finrank_bot,add_zero] at t
  rw [j.eq_bot,finrank_bot,add_zero] at z
  have a := (P ⊔ H ⊔ Qᗮ).finrank_le
  have c := Q.finrank_add_finrank_orthogonal
  omega

theorem small (hard : Rigid D (fun R => op R) r ζ)
    (prec : ε ≤ ζ)
    (size : 2*finrank ℝ H ≤ finrank ℝ E) (f : Fixed D id H.starProjection ε) :
    finrank ℝ H ≤ r := by
  have h := H.finrank_add_finrank_orthogonal
  rcases hard H (fun x g => (f x g).trans prec) with a|a <;> omega

def Cell (l t : Finset I) (k : ℕ) := t ⊆ l ∧ l.card ≤ k * t.card

theorem self (l : Finset I) {k : ℕ} (x : 0 < k) : Cell l l k :=
  ⟨Subset.rfl,le_mul_of_one_le_left (by omega) x⟩

theorem next (h : Cell l s (k^i)) (x : Cell s t k) : Cell l t (k^(i+1)) := by
  refine ⟨Subset.trans x.1 h.1,?_⟩
  rw [pow_succ,mul_assoc]
  exact h.2.trans (Nat.mul_le_mul_left _ x.2)

def cost (m : ℕ) (ε : ℝ) := 4*(ε+(m:ℝ)^30*ε)
def radius (m : ℕ) := 4*((m:ℝ)⁻¹+(m:ℝ)⁻¹)

structure Geometry (D : Finset (Rot E)) (J K : E →L[ℝ] E) (r m : ℕ) (ζ : ℝ) : Prop where
  jk : ScalarList J K
  cj : ∀ U ∈ D, J*op U = op U*J
  ck : ∀ U ∈ D, K*op U = op U*K
  hard : Rigid D (fun U => op U) r ζ
  room : 5*r ≤ finrank ℝ E
  big : 80000 ≤ (m:ℝ)
  dim : (finrank ℝ E:ℝ) ≤ m

structure Space (D : Finset (Rot E)) (J K : E →L[ℝ] E) (r : ℕ)
    (ε : ℝ) (P : Submodule ℝ E) : Prop where
  rank : finrank ℝ P ≤ r
  field : forbidden J K P = P
  fixed : Fixed D id P.starProjection ε

theorem bot (e : 0 ≤ ε) : Space D J K r ε ⊥ := by
  refine ⟨by simp,by simp [forbidden],fun R _ => ?_⟩
  simpa [commError] using e

theorem shrink {A : Finset (Rot E)} (h : Space D J K r ε P) (a : A ⊆ D)
    (d : ε ≤ δ) : Space A J K r δ P :=
  ⟨h.rank,h.field,fun i j => (h.fixed i (a j)).trans d⟩

theorem enlarge (g : Geometry D J K r m ζ) (h : Space D J K r ε P)
    (p : 0 ≤ ε) (f : (m:ℝ)^30*ε ≤ ζ) :
    ∃ Q : Submodule ℝ E, P ≤ Q ∧ Space D J K r (cost m ε) Q ∧
      Captures D id r ε (radius m) Q := by
  obtain ⟨Q,a,b,c,d,v⟩ := ExactNesting.field g.jk g.cj g.ck g.hard g.room g.big g.dim
    p f h.field h.rank h.fixed
  exact ⟨Q,a,⟨b,c,d⟩,v⟩


theorem precise (a : 80000 ≤ (m:ℝ)) : radius m < 1 := by
  have b : (m:ℝ)⁻¹ ≤ 1/16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold radius
  linarith

theorem step (g : Geometry D J K r m ζ) (h : Space D J K r ε P)
    (p : 0 ≤ ε) (f : (m:ℝ)^30*ε ≤ ζ)
    (v : H ≤ Pᗮ) (w : 2*finrank ℝ H ≤ finrank ℝ E)
    (fixed : Fixed D id H.starProjection ε) :
    ∃ Q : Submodule ℝ E, Space D J K r (cost m ε) Q ∧
      finrank ℝ P + finrank ℝ H ≤ finrank ℝ Q := by
  obtain ⟨Q,a,b,c⟩ := enlarge g h p f
  have y : 1 ≤ (m:ℝ)^30 := one_le_pow₀ (by linarith [g.big] : 1 ≤ (m:ℝ))
  have z := small g.hard ((le_mul_of_one_le_left p y).trans f) w fixed
  exact ⟨Q,b,increase a v c (precise g.big) z fixed⟩

def Stops (F : Finset I → Finset (Rot E)) (s : Finset I) (k n r : ℕ)
    (ε : ℝ) (P : Submodule ℝ E) :=
  ∀ t, Cell s t k → ∀ H : Submodule ℝ E, H ≤ Pᗮ →
    2*finrank ℝ H ≤ finrank ℝ E → Fixed (F t) id H.starProjection ε →
      n * finrank ℝ H ≤ r

variable {θ α β : ℕ → ℝ}

structure Stages (F : Finset I → Finset (Rot E)) (l : Finset I)
    (J K : E →L[ℝ] E) (r m n k : ℕ) (θ α β : ℕ → ℝ) (ζ : ℝ) : Prop where
  mono : Monotone F
  count : 0 < n
  room : 0 < k
  start : 0 ≤ θ 0
  pos : ∀ i, i < n → 0 ≤ α i
  tests : ∀ i, i < n → θ i ≤ α i
  delay : ∀ i, i < n → cost m (α i) ≤ θ (i+1)
  second : ∀ i, i < n → cost m (α i) ≤ β i
  limit : ∀ i, i < n → (m:ℝ)^30 * β i ≤ ζ
  geometry : ∀ i, i ≤ n → ∀ s, Cell l s (k^i) → Geometry (F s) J K r m ζ

variable (w : Stages F l J K r m n k θ α β ζ)
include w

theorem budget (u : i < n) : (m:ℝ)^30 * α i ≤ ζ := by
  have c : α i ≤ cost m (α i) := by
    unfold cost
    have p := w.pos i u
    linarith only [p,show 0 ≤ (m:ℝ)^30 * α i by positivity]
  exact (mul_le_mul_of_nonneg_left (c.trans (w.second _ u)) (by positivity)).trans (w.limit _ u)

theorem ascend (u : i < n) (c : Cell l s (k^i)) (a : Space (F s) J K r (θ i) P)
    (z : ¬ Stops F s k n r (α i) P) :
    ∃ t, Cell l t (k^(i+1)) ∧ ∃ Q : Submodule ℝ E,
      Space (F t) J K r (θ (i+1)) Q ∧ n*finrank ℝ P+r < n*finrank ℝ Q := by
  unfold Stops at z
  push Not at z
  obtain ⟨t,h,H,b,d,x,y⟩ := z
  have h' := next c h
  obtain ⟨Q,f,q⟩ := step (w.geometry _ u _ h') (shrink a (w.mono h.1) (w.tests _ u))
    (w.pos _ u) (budget w u) b d x
  refine ⟨t,h',Q,shrink f Subset.rfl (w.delay _ u),?_⟩
  have e := Nat.mul_le_mul_left n q
  rw [Nat.mul_add] at e
  omega


theorem stage : ∃ i, i < n ∧ ∃ s, Cell l s (k^i) ∧ ∃ P : Submodule ℝ E,
    Space (F s) J K r (θ i) P ∧ Stops F s k n r (α i) P := by
  by_contra! bad
  have induction_step (i : ℕ) (y : i ≤ n) :
      ∃ s, Cell l s (k^i) ∧ ∃ P : Submodule ℝ E,
        Space (F s) J K r (θ i) P ∧ (i=0 ∨ i*r < n*finrank ℝ P) := by
    induction i with
    | zero => exact ⟨l,self l (by simp),⊥,bot w.start,.inl rfl⟩
    | succ i ih =>
      obtain ⟨s,h,P,a,b⟩ := ih (by omega)
      obtain ⟨t,q,Q,c,d⟩ := ascend w y h a (bad i y s h P a)
      refine ⟨t,q,Q,c,.inr ?_⟩
      rw [Nat.succ_mul]
      rcases b with rfl | b
      · simpa using (lt_of_le_of_lt (Nat.le_add_left _ _) d)
      · omega
  obtain ⟨_,_,P,a,b⟩ := induction_step n le_rfl
  exact (b.resolve_left w.count.ne').not_ge (Nat.mul_le_mul_left n a.rank)

theorem both :
    ∃ i, i < n ∧ ∃ s, Cell l s (k^i) ∧ ∃ P Q : Submodule ℝ E,
      Space (F s) J K r (θ i) P ∧ Stops F s k n r (α i) P ∧ P ≤ Q ∧
      Space (F s) J K r (cost m (α i)) Q ∧ Captures (F s) id r (α i) (radius m) Q ∧
      ∀ t, Cell s t k → ∃ R : Submodule ℝ E,
        Q ≤ R ∧ Space (F t) J K r (cost m (β i)) R ∧ Captures (F t) id r (β i) (radius m) R := by
  obtain ⟨i,y,s,c,P,a,z⟩ := stage w
  obtain ⟨Q,h,e,v⟩ := enlarge (w.geometry i y.le s c)
    (shrink a Subset.rfl (w.tests _ y)) (w.pos _ y) (budget w y)
  refine ⟨i,y,s,c,P,Q,a,z,h,e,v,?_⟩
  intro t u
  have p : 0 ≤ cost m (α i) := by
    have b := w.pos i y
    unfold cost
    positivity
  exact enlarge (w.geometry _ y t (next c u))
    (shrink e (w.mono u.1) (w.second _ y)) (p.trans (w.second _ y)) (w.limit _ y)

end Growth.RankStage
end

/- Passing from an ordinary scalar approximation to the supported
   approximation in the first local test. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScalarBody
open Finset Join LinkRotation VariableRank ScalarResidual CoarseFit
open DirectSumList SingleCapture
open scoped Classical
set_option maxHeartbeats 305000

variable {A B J : Type} [Fintype A] [Fintype B] {X Y : A → B → ℝ}
  {u d s r η δ κ : ℝ} {l : Finset J} {p : A → ℝ} {R : A → A → ℝ} {S : B → B → ℝ}
  {W : J → A → A → ℝ} {Z : J → B → B → ℝ}

def cross (p : A → ℝ) (R : A → A → ℝ) (i j : A) := (p i - p j)*R i j

theorem commutator (f : rotate R S Y = Y) (p : A → ℝ) :
    sub (keep p Y) (rotate R S (keep p Y)) = rotate (cross p R) S Y := by
  funext i j
  have eq := congrFun (congrFun f i) j
  rw [sub,keep,← eq,LinkRotation.form,LinkRotation.form,LinkRotation.form]
  simp only [keep,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold cross; ring

theorem upper (o : Iso S) (R : A → A → ℝ) (Y : A → B → ℝ) :
    mass (rotate R S Y) ≤ mass R * mass Y := by
  have eq : mass (rotate R S Y) = mass (row R Y) := by
    refine sum_congr rfl fun i _ => ?_
    simpa only [rotate,sq] using o (row R Y i) (row R Y i)
  rw [eq]
  conv_rhs => rhs; unfold mass
  rw [mass,sum_comm,sum_comm (f:=fun i j => Y i j ^ 2),mul_sum]
  exact sum_le_sum fun j _ => cut_all R (fun i => Y i j)

theorem cross_size (b : Block p) (t : MovingMask.Almost p R η) :
    mass (cross p R) ≤ ((Fintype.card A:ℝ)*η)^2 := by
  have v (i j : A) : (cross p R i j)^2 ≤ η^2 := by
    by_cases h : p i = p j
    · simp [cross,h,sq_nonneg]
    have m := pow_le_pow_left₀ (abs_nonneg _) (t i j h) 2
    rw [sq_abs] at m
    rcases b i with f|f <;> rcases b j with g|g <;> simp [cross,f,g,sq_nonneg,m]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => v i j) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bounded (h : Near (sub X Y) u κ) (small : u*d⁻¹ ≤ 1/16)
    (hκ : κ ≤ 1) (one : mass X ≤ 1) (hd : 0 < d) (f : Cut Y (d⁻¹*mass Y)) :
    mass Y ≤ 36 := by
  have c := mass_pos Y
  have q := magnitude h small hκ one hd f c (by linarith)
  have z : sub X (sub X Y) = Y := funext fun i => funext fun j => sub_sub_cancel _ _
  have v := twice X (sub X Y)
  rw [z] at v
  linarith only [v,one,q]

theorem motion (a : mass Y ≤ 36) (f : rotate R S Y = Y)
    (o : Iso S) (b : Block p) (t : MovingMask.Almost p R η)
    (d : (6*(Fintype.card A:ℝ)*η)^2 ≤ δ^2) :
    mass (sub (keep p Y) (rotate R S (keep p Y))) ≤ δ^2 := by
  rw [commutator f]
  refine (upper o _ _).trans ((mul_le_mul (cross_size b t) a (mass_pos _)
    (sq_nonneg _)).trans ?_)
  exact le_trans (le_of_eq (by ring)) d

theorem cost (b : Block p) (f : Cut Y (d⁻¹*s)) (hs : 0 ≤ s) (hd : 0 < d) :
    (∑ i, p i) * (d⁻¹*s) ≤ mass (keep p Y) + ((Fintype.card A:ℝ)*(d⁻¹*s) - mass Y) := by
  have g (i : A) :
      p i * (d⁻¹*s) + ∑ j, Y i j ^ 2 ≤ (∑ j, keep p Y i j ^ 2) + d⁻¹*s := by
    have e := Join.reverse f (by positivity) (fun j => if i = j then 1 else 0)
    have v : ∑ j, Y i j ^ 2 ≤ d⁻¹*s := by simpa using e
    rcases b i with y|y
    · simpa only [y,keep,zero_mul,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add] using v
    · simp [keep,y,add_comm]
  have z := sum_le_sum (s:=univ) fun i _ => g i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at z
  unfold mass
  linarith only [z]


theorem large (b : Block p) (f : Cut Y (d⁻¹*mass Y)) (hd : 0 < d)
    (eq : d = Fintype.card A) (l : d/2 + r ≤ ∑ i, p i) :
    (1/2+r*d⁻¹)*mass Y ≤ mass (keep p Y) := by
  have h := cost b f (mass_pos Y) hd
  rw [← eq,← mul_assoc d,mul_inv_cancel₀ hd.ne',one_mul,sub_self,add_zero] at h
  have e : 1/2+r*d⁻¹ = (d/2+r)*d⁻¹ := by field_simp
  rw [e,mul_assoc]
  exact (mul_le_mul_of_nonneg_right l (mul_nonneg (by positivity) (mass_pos Y))).trans h

theorem project (h : Near (sub X Y) u κ) (hp : Block p)
    (z : ∀ i, p i = 0 → ∀ j, X i j = 0) :
    Near (sub X (keep p Y)) u κ := by
  have e : sub X (keep p Y) = mask p (fun _ => 1) (sub X Y) := by
    funext i j
    rcases hp i with e|e
    · simp [sub,mask,keep,e,z i e]
    · simp [sub,mask,keep,e]
  rw [e]
  exact compressed _ _ hp (fun _ => .inr rfl) h

variable {n : ℕ} {H : Fin n → A → B → ℝ}

def combine (H : Fin n → A → B → ℝ) (c : Fin n → ℝ) (i : A) (j : B) :=
  ∑ k, H k i j * c k

theorem pairing (c : Fin n → ℝ) (hp : Block p)
    (z : ∀ i, p i = 0 → ∀ j, X i j = 0) :
    dot X (keep p (combine H c)) = ∑ i, dot X (H i) * c i := by
  have r (i : A) (j : B) :
      X i j * keep p (combine H c) i j = ∑ k, X i j * H k i j * c k := by
    rcases hp i with e|e
    · simp [z i e]
    · simp only [keep,combine,e,one_mul,mul_sum,mul_assoc]
  simp only [dot,r,sum_mul]
  rw [sum_comm (f:=fun k i => ∑ j, X i j * H k i j * c k)]
  exact sum_congr rfl fun _ _ => sum_comm

def Full (H : Fin n → A → B → ℝ) (X : A → B → ℝ) (l : Finset J)
    (W : J → A → A → ℝ) (Z : J → B → B → ℝ) (d u κ : ℝ) :=
  ∃ c, let Y := combine H c
       Cut Y (d⁻¹ * mass Y) ∧ (∑ i, c i ^ 2) ≤ mass Y ∧
       (∀ i ∈ l, rotate (W i) (Z i) Y = Y) ∧ Near (sub X Y) u κ

theorem supported (h : Full H X l W Z d u κ)
    (hp : Block p) (z : ∀ i, p i = 0 → ∀ j, X i j = 0)
    (one : mass X ≤ 1) (o : ∀ i ∈ l, Iso (Z i))
    (small : u*d⁻¹ ≤ 1/16) (hκ : κ ≤ 1) (hd : 0 < d)
    (eq : d = Fintype.card A) (rnk : d/2+r ≤ ∑ i, p i)
    (mov : ∀ i ∈ l, MovingMask.Almost p (W i) η)
    (loss : (6*d*η)^2 ≤ δ^2) : Initial H X p l W Z δ d r u κ := by
  obtain ⟨c,f,t,w,a⟩ := h
  refine ⟨keep p (combine H c),mass (combine H c),c,mass_pos _,contract hp f,
    large hp f hd eq rnk,t,pairing c hp z,?_,?_,project a hp z⟩
  · intro i u j
    simp [keep,u]
  · intro i k
    exact motion (bounded a small hκ one hd f) (w _ k) (o _ k) hp (mov _ k) (by rwa [← eq])


open SlotSpectrum CellAction ThresholdCell RepeatedInput CutSlots SlotAction

variable {D I : Type} [Fintype D] [DecidableEq I]
  {p' : D → ℝ} {m : ℕ} {W' : J → D → D → ℝ} {U : J × J → D → D → ℝ}
  {s' : Finset I} {G : Fin n → D → (s' → D) → ℝ} {a ε : ℝ}

def Ordinary (s : Finset I) (p : D → ℝ) (W : J → D → D → ℝ)
    (U : J × J → D → D → ℝ) (l : Finset J)
    (H : Fin n → D → (s → D) → ℝ) (m : ℕ) (a ε d u κ : ℝ) :=
  ∀ t, Allow l t m a 1 → ∀ X : FrontRow s D → ℝ,
    Support p X → normSq X ≤ 1 → a ≤ normSq X → Steady W t X ε →
    Full H (view X) (t ×ˢ t) U (parallel s U) d u κ

theorem preliminary (h : Ordinary s' p' W' U l G m a ε d u κ)
    (o : ∀ i ∈ l, Dot (W' i)) (v : Pairs W' l U)
    (hp : Block p') (small : u*d⁻¹ ≤ 1/16) (hκ : κ ≤ 1) (hd : 0 < d)
    (eq : d = Fintype.card D) (rnk : d/2+r ≤ ∑ i, p' i)
    (mov : ∀ i ∈ l ×ˢ l, MovingMask.Almost p' (U i) η)
    (loss : (6*d*η)^2 ≤ δ^2) :
    Preliminary s' p' W' U l G m a ε δ d r u κ := by
  intro t y X w q z x
  have s : t ⊆ l := y.choose_spec.2.1
  have supp : ∀ i, p' i = 0 → ∀ j, view X i j = 0 :=
    fun i k j => w (Doubling.extra s' D (j,i)) k
  refine supported (h t y X w q z x) hp supp ((size X).le.trans q) ?_
    small hκ hd eq rnk ?_ loss
  · exact fun i hi => box_iso _ (dots o v s i hi)
  · exact fun i hi => mov i (Finset.product_subset_product s s hi)

end Growth.ScalarBody
end

/- Finite-dimensional coordinates adapted to two nested small
   subspaces. A second change of frame preserves the larger mask
   as a labelled coordinate projection. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TwoFrames
open Finset Module Submodule InnerProductSpace DirectSumList TraceLoss
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 325000

variable {E D : Type} [Fintype D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P H Q : Submodule ℝ E}
  {b : OrthonormalBasis D ℝ E} {p q : D → ℝ}

theorem reduced (h : P ≤ Q) (x : E) : P.starProjection (Q.starProjection x) = P.starProjection x :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x

theorem choices (h : P ≤ Q) (x : E) (a : ℝ)
    (v : P.starProjection x + Q.starProjection x = a • x) :
    (P.starProjection x = 0 ∨ P.starProjection x = x) ∧
    (Q.starProjection x = 0 ∨ Q.starProjection x = x) := by
  have p := congrArg P.starProjection v
  rw [map_add,starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),
      reduced h,map_smul,← two_smul ℝ] at p
  have q := congrArg Q.starProjection v
  rw [map_add,starProjection_eq_self_iff.mpr (h (P.starProjection_apply_mem _)),
      starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem _),map_smul,v] at q
  by_cases z : a = 0
  · subst a
    rw [zero_smul] at p v
    have y := (smul_eq_zero.mp p).resolve_left (by norm_num)
    rw [y,zero_add] at v
    exact ⟨.inl y,.inl v⟩
  have e : Q.starProjection x = x := (smul_right_injective E z q).symm
  refine ⟨?_,.inr e⟩
  by_cases k : P.starProjection x = 0
  · exact .inl k
  have u : (2:ℝ) = a := smul_left_injective ℝ k p
  rw [← u,two_smul,e,add_left_inj] at v
  exact .inr v

def Mask (b : OrthonormalBasis D ℝ E) (p : D → ℝ) (P : Submodule ℝ E) :=
  Block p ∧ ∀ i, Pᗮ.starProjection (b i) = p i • b i

theorem make (b : OrthonormalBasis D ℝ E) (P : Submodule ℝ E)
    (v : ∀ i, Pᗮ.starProjection (b i) = 0 ∨ Pᗮ.starProjection (b i) = b i) :
    ∃ p, Mask b p P := by
  refine ⟨fun i => if Pᗮ.starProjection (b i) = 0 then 0 else 1,?_,?_⟩
  · intro i
    dsimp only
    split <;> simp
  intro i
  dsimp only
  split
  next h => simp [h]
  next h => simpa using (v i).resolve_left h

theorem common (D : Type) [Fintype D] (f : Fintype.card D = finrank ℝ E) (h : P ≤ Q) :
    ∃ (b : OrthonormalBasis D ℝ E) (p q : D → ℝ), Mask b p P ∧ Mask b q Q := by
  have v : (Qᗮ.starProjection + Pᗮ.starProjection).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪Qᗮ.starProjection x + Pᗮ.starProjection x,y⟫ =
      ⟪x,Qᗮ.starProjection y + Pᗮ.starProjection y⟫
    rw [inner_add_left,inner_add_right,inner_starProjection_left_eq_right,
      inner_starProjection_left_eq_right]
  obtain ⟨c,d,w⟩ := exists_diagonal v
  let e : Fin (finrank ℝ E) ≃ D := Fintype.equivOfCardEq (by simp [f])
  let b := c.reindex e
  have t (i : D) : Qᗮ.starProjection (b i) + Pᗮ.starProjection (b i) = d (e.symm i) • b i := by
    unfold b
    rw [OrthonormalBasis.reindex_apply]
    exact w.eval _
  obtain ⟨p,u⟩ := make b P (fun i => (choices (orthogonal_le h) _ _ (t i)).2)
  obtain ⟨q,y⟩ := make b Q (fun i => (choices (orthogonal_le h) _ _ (t i)).1)
  exact ⟨b,p,q,u,y⟩


def selected (p : D → ℝ) := univ.filter fun i => p i = 1

theorem eval (hp : Block p) (i : D) :
    (if i ∈ selected p then (1:ℝ) else 0) = p i := by
  rcases hp i with h|h <;> simp [selected,h]

theorem axis_eq (v : Mask b p P) : axis b (selected p) = Pᗮ := by
  have e (x : E) :
      (axis b (selected p)).starProjection x = Pᗮ.starProjection x := by
    rw [← b.sum_repr' x,map_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,axis_proj,eval v.1,v.2]
  ext x
  rw [← starProjection_eq_self_iff,e,starProjection_eq_self_iff]

theorem count (v : Mask b p P) : (selected p).card = finrank ℝ Pᗮ := by
  rw [← axis_rank b,axis_eq v]

theorem rank (v : Mask b p P) : (∑ i, p i) = finrank ℝ Pᗮ := by
  rw [← count v]
  exact (sum_congr rfl (fun i _ => (eval v.1 i).symm)).trans (by simp)

theorem contains (v : Mask b p P) (i : D) (h : p i = 1) : b i ∈ Pᗮ := by
  have e := v.2 i
  rwa [h,one_smul,starProjection_eq_self_iff] at e

theorem excludes (v : Mask b p P) (i : D) (h : p i = 0) : b i ∈ P := by
  have e := v.2 i
  rwa [h,zero_smul,starProjection_apply_eq_zero_iff,orthogonal_orthogonal] at e

theorem nested (v : Mask b p P) (w : Mask b q Q) (h : P ≤ Q) : Nested q p := by
  intro i t
  have e := v.2 i
  rw [starProjection_eq_self_iff.mpr (orthogonal_le h (contains w i t))] at e
  rcases v.1 i with z|z
  · rw [z,zero_smul] at e
    exact (b.orthonormal.ne_zero i e).elim
  exact z


theorem extend (v : Mask b p P) (h : P ≤ Q) :
    ∃ (c : OrthonormalBasis D ℝ E) (q : D → ℝ), Mask c p P ∧ Mask c q Q := by
  have card : Fintype.card D = finrank ℝ E := (finrank_eq_card_basis b.toBasis).symm
  obtain ⟨c,t,r,a,d⟩ := common D card h
  obtain ⟨σ,u⟩ := Equiv.Perm.exists_map_finset_eq (selected t) (selected p)
    ((count a).trans (count v).symm)
  have e (i : D) : t (σ.symm i) = p i := by
    have w : i ∈ selected p ↔ σ.symm i ∈ selected t := by
      rw [← u,Finset.mem_map]
      constructor
      · rintro ⟨j,g,rfl⟩
        simpa using g
      exact fun x => ⟨_,x,σ.apply_symm_apply i⟩
    rw [← eval v.1 i,← eval a.1 (σ.symm i)]
    simp only [w]
  refine ⟨c.reindex σ,fun i => r (σ.symm i),⟨v.1,?_⟩,⟨fun i => d.1 (σ.symm i),?_⟩⟩
  · intro i
    rw [OrthonormalBasis.reindex_apply,a.2,e]
  intro i
  rw [OrthonormalBasis.reindex_apply,d.2]

theorem loss (v : Mask b p P) (w : Mask b q Q) :
    (∑ i, (p i - q i)) ≤ (finrank ℝ Q:ℝ) := by
  rw [sum_sub_distrib,rank v,rank w]
  have z : finrank ℝ Pᗮ ≤ finrank ℝ Q + finrank ℝ Qᗮ := by
    rw [Q.finrank_add_finrank_orthogonal]
    exact Pᗮ.finrank_le
  exact sub_le_iff_le_add.mpr (by exact_mod_cast z)

theorem diagonal (v : Mask b p P) : Diagonal b Pᗮ.starProjection p :=
  ⟨Pᗮ.starProjection_isSymmetric,v.2⟩

theorem retained (v : Mask b p P) (x : E) (i : D) :
    ⟪b i,Pᗮ.starProjection x⟫ = p i * ⟪b i,x⟫ := by
  rw [← inner_starProjection_left_eq_right,v.2,real_inner_smul_left]


open SlotAction LinkRotation SpectralMotion

variable {x : D → ℝ} {V : D → D → ℝ} {U : Rot E} {F : Finset D}

def coord (b : OrthonormalBasis D ℝ E) (x : D → ℝ) := ∑ i, x i • b i

omit [FiniteDimensional ℝ E] in
theorem pairing (b : OrthonormalBasis D ℝ E) (x : D → ℝ) (v : E) :
    ⟪coord b x,v⟫ = ∑ i, x i * ⟪b i,v⟫ := by simp [coord,sum_inner,real_inner_smul_left]

omit [FiniteDimensional ℝ E] in
theorem component (b : OrthonormalBasis D ℝ E) (x : D → ℝ) (i : D) :
    ⟪b i,coord b x⟫ = x i := by
  simp [coord,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]

omit [FiniteDimensional ℝ E] in
theorem dot (b : OrthonormalBasis D ℝ E) (x y : D → ℝ) :
    ⟪coord b x,coord b y⟫ = ∑ i, x i * y i := by simp_rw [pairing,component]

omit [FiniteDimensional ℝ E] in
theorem expand (b : OrthonormalBasis D ℝ E) (v : E) :
    coord b (fun i => ⟪b i,v⟫) = v := b.sum_repr' v

theorem size_coord (v : Mask b p P) (x : D → ℝ) :
    (∑ i, (p i * x i)^2) = ‖Pᗮ.starProjection (coord b x)‖^2 := by
  have f (i : D) : p i * x i = ⟪b i,Pᗮ.starProjection (coord b x)⟫ := by
    rw [retained v,component]
  simp_rw [f,← real_inner_self_eq_norm_sq]
  symm
  rw [← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [sq,real_inner_comm (b i)]

theorem supported (v : Mask b p P) (h : ∀ i, p i = 0 → x i = 0) :
    coord b x ∈ Pᗮ := by
  unfold coord
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases v.1 i with w|w
  · simp [h _ w]
  exact Pᗮ.smul_mem _ (contains v _ w)

theorem reframe (b : OrthonormalBasis D ℝ E) (v : Dot (SpectralList.swap V)) :
    ∃ c : OrthonormalBasis D ℝ E, ∀ i, c i = coord b (V i) := by
  let u := fun i => coord b (V i)
  have o : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    exact fun i j => (dot b (V i) (V j)).trans (v i j)
  have h : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    have r := finrank_span_eq_card o.linearIndependent
    exact le_of_eq (Submodule.eq_top_of_finrank_eq
      (r.trans (finrank_eq_card_basis b.toBasis).symm)).symm
  refine ⟨OrthonormalBasis.mk o h,fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]

def mixed (b c : OrthonormalBasis D ℝ E) (U : Rot E) (i j : D) := ⟪b i,U (c j)⟫
def matrix (b : OrthonormalBasis D ℝ E) (U : Rot E) := mixed b b U

omit [FiniteDimensional ℝ E] in
theorem orthogonal (b c : OrthonormalBasis D ℝ E) (U : Rot E) : Dot (mixed b c U) := by
  intro i j
  have a := b.sum_inner_mul_inner (U (c i)) (U (c j))
  rw [U.inner_map_map,orthonormal_iff_ite.mp c.orthonormal] at a
  exact (sum_congr rfl fun k _ => by unfold mixed;rw [real_inner_comm (U (c i)) (b k)]).trans a

omit [FiniteDimensional ℝ E] in
theorem product (b c f : OrthonormalBasis D ℝ E) (U W : Rot E) :
    CellAction.Compose (mixed b c U) (mixed c f W) (mixed b f (U*W)) := by
  intro i j
  change (∑ k, ⟪b i,U (c k)⟫*⟪c k,W (f j)⟫) = ⟪b i,U (W (f j))⟫
  conv_rhs => rw [← c.sum_repr' (W (f j)),map_sum,inner_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,real_inner_smul_right,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem read (b : OrthonormalBasis D ℝ E) (U : Rot E) (x : D → ℝ) (i : D) :
    act (matrix b U) x i = ⟪b i,U (coord b x)⟫ := by
  rw [coord,map_sum,inner_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,real_inner_smul_right,mul_comm];rfl

omit [FiniteDimensional ℝ E] in
theorem entry (b : OrthonormalBasis D ℝ E) (U : Rot E)
    (V : D → D → ℝ) (i j : D) :
    SpectralMotion.entry V (matrix b U) i j =
      ⟪coord b (V i),U (coord b (V j))⟫ := by
  rw [pairing,SpectralMotion.entry,LinkRotation.act]
  simp_rw [read]


open ChangeFrame MovingMask
variable {c : OrthonormalBasis D ℝ E} {η : ℝ}

theorem stable (b : OrthonormalBasis D ℝ E) (U : Rot E)
    (v : ∀ i, c i = coord b (V i)) (p : 0 ≤ η) (t : Stable V F (matrix b U) η) :
    commError (axis c F).starProjection U ≤ (Fintype.card D:ℝ)^2 * η := by
  let a (i : D) := if i ∈ F then (1:ℝ) else 0
  have d : Diagonal c (axis c F).starProjection a :=
    ⟨(axis c F).starProjection_isSymmetric,axis_proj c F⟩
  refine entry_bound c _ p ?_
  intro i j
  rw [d.entry,op_apply,v i,v j,← entry]
  by_cases u : i ∈ F
  · by_cases s : j ∈ F
    · simpa [a,u,s] using p
    simpa [a,u,s] using t i j (fun _ => s) (fun x => (x u).elim)
  by_cases s : j ∈ F
  · simpa [a,u,s] using t i j (fun x => (u x).elim) (fun _ => s)
  simpa [a,u,s] using p

theorem almost (v : Mask b p P) (t : commError P.starProjection U ≤ η) :
    Almost p (matrix b U) η := by
  intro i j n
  have h : commError Pᗮ.starProjection U ≤ η := by
    rw [commError,show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,sub_mul,mul_sub,mul_one,one_mul,
      sub_sub_sub_cancel_left,norm_sub_rev]
    exact t
  have z := (entry_le b (Pᗮ.starProjection*op U-op U*Pᗮ.starProjection) i j).trans h
  rw [(diagonal v).entry,op_apply] at z
  rcases v.1 i with a|a <;> rcases v.1 j with y|y <;>
    simp [a,y,matrix,mixed] at n z ⊢ <;> exact z

theorem change (v : Mask b p P) (w : Mask c p P) :
    Admits p (mixed c b 1) := by
  refine ⟨orthogonal c b _,?_⟩
  intro i j n
  have e : p i * ⟪c i,b j⟫ = p j * ⟪c i,b j⟫ := by
    rw [← retained w,v.2,real_inner_smul_right]
  have z := (mul_eq_mul_right_iff.mp e).resolve_left n
  simp [mixed,z]

omit [FiniteDimensional ℝ E] in
theorem conjugate (b c : OrthonormalBasis D ℝ E) (U : Rot E) :
    Conj (mixed c b 1) (matrix b U) (matrix c U) := by
  refine ⟨mixed c b U,?_,?_⟩
  · simpa only [matrix,one_mul] using product c b b 1 U
  simpa only [matrix,mul_one] using product c c b U 1

omit [FiniteDimensional ℝ E] in
theorem relative {J : Type} (b : OrthonormalBasis D ℝ E) (T : J → Rot E) (l : Finset J) :
    CellAction.Pairs (fun i => matrix b (T i)) l
      (fun p => matrix b ((T p.1)⁻¹*T p.2)) := by
  intro i _ j _
  simpa only [matrix,← mul_assoc,mul_inv_cancel,one_mul] using product b b b (T i) ((T i)⁻¹*T j)


variable {I : Type} {W : I → Rot E} {L : Finset (Rot E)} {l : Finset I}
  {ε δ ζ a : ℝ} {r : ℕ}

def Family (b : OrthonormalBasis D ℝ E) (W : I → Rot E) (i : I) := matrix b (W i)

def Control (W : I → Rot E) (l : Finset I) (L : Finset (Rot E)) (δ ε : ℝ) :=
  ∀ H : Submodule ℝ E, Fixed l W H.starProjection δ → Fixed L id H.starProjection ε

theorem captured (v : Mask b p P)
    (h : Captures L id r ε δ P) (pos : 0 ≤ η) (n : 0 ≤ δ)
    (g : Rigid L (fun x => op x) r ζ) (z : ε ≤ ζ)
    (w : Control W l L ((Fintype.card D:ℝ)^2*η) ε) :
    SingleCapture.Captures (Family b W) l p η (δ^2) := by
  intro V _ y F m j i k
  obtain ⟨c,u⟩ := reframe b y
  have e : 2*finrank ℝ (axis c F) ≤ finrank ℝ E := by
    rw [axis_rank,finrank_eq_card_basis c.toBasis]
    exact m
  have mov := w (axis c F) (fun i a => stable b (W i) u pos (j i a))
  have lim := RankStage.small g z e mov
  have a : c i ∈ axis c F := subset_span ⟨⟨i,k⟩,rfl⟩
  have p := h.dual lim mov a n
  rw [size_coord v,← u]
  rw [c.orthonormal.norm_eq_one,mul_one] at p
  exact pow_le_pow_left₀ (norm_nonneg _) p 2

theorem limited (v : Mask b p P)
    (h : ∀ H : Submodule ℝ E, H ≤ Pᗮ → 2*finrank ℝ H ≤ finrank ℝ E →
      Fixed L id H.starProjection ε → (finrank ℝ H:ℝ) ≤ a)
    (pos : 0 ≤ η) (w : Control W l L ((Fintype.card D:ℝ)^2*η) ε) :
    FitSpectrum.Limit (Family b W) l p η a := by
  intro V _ y F m f j
  obtain ⟨c,u⟩ := reframe b y
  have e : 2*finrank ℝ (axis c F) ≤ finrank ℝ E := by
    rw [axis_rank,finrank_eq_card_basis c.toBasis]
    exact m
  have mov := w (axis c F) (fun i a => stable b (W i) u pos (j i a))
  have k : axis c F ≤ Pᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change c i.val ∈ Pᗮ
    rw [u]
    exact supported v (f i.val i.prop)
  rw [← axis_rank c F]
  exact h _ k e mov
end Growth.TwoFrames
end

/- Control by relative rotations on the original set of letters or
   one of its cells. Repeated pairs are harmless. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.Letters
open Finset Module Submodule InnerProductSpace RankStage TwoFrames
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 355000

variable {E I D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : I → Rot E} {l s t : Finset I} {a ε ζ δ η : ℝ}

def pair (W : I → Rot E) (i : I × I) := (W i.1)⁻¹ * W i.2

def rel (W : I → Rot E) (l : Finset I) := (l ×ˢ l).image (pair W)

theorem mono (W : I → Rot E) : Monotone (rel W) := by
  intro s t h
  exact Finset.image_mono _ (Finset.product_subset_product h h)

theorem member {i : I × I} (x : i ∈ l ×ˢ l) : pair W i ∈ rel W l :=
  mem_image_of_mem _ x

theorem distance (M : E →L[ℝ] E) (U V : Rot E) :
    commError M (U⁻¹ * V) ≤ commError M U + commError M V := by
  have z : op U * op (U⁻¹ * V) = op V := by rw [← map_mul,mul_inv_cancel_left]
  have y : op (U⁻¹ * V) * op V⁻¹ = op U⁻¹ := by rw [← map_mul,mul_inv_cancel_right]
  rw [commError,← op_left U,← op_right V⁻¹,mul_sub,sub_mul,
    ← mul_assoc (op U) (op _),z,← mul_assoc (op U) M,mul_assoc _ _ (op V⁻¹),y,
    commError_as_conjugate,commError_as_conjugate]
  have x := norm_add_le (op U*M*op U⁻¹-M) (M-op V*M*op V⁻¹)
  rwa [sub_add_sub_cancel,norm_sub_rev _ M] at x

variable [FiniteDimensional ℝ E]

theorem direct (W : I → Rot E) (l : Finset I) (h : a ≤ ε) :
    Control (pair W) (l ×ˢ l) (rel W l) a ε := by
  intro H f U v
  obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp v
  exact (f i g).trans h

theorem double (W : I → Rot E) (l : Finset I) (h : 2 * a ≤ ε) :
    Control W l (rel W l) a ε := by
  intro H f U v
  obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨u,w⟩ := Finset.mem_product.mp g
  rw [two_mul] at h
  exact (distance _ _ _).trans ((add_le_add (f _ u) (f _ w)).trans h)

theorem cell {j k n : ℕ} (u : ThresholdCell.Allow l s n a j)
    (v : (2*n+1)^(⌊1/a⌋₊^j) ≤ k) : Cell l s k := by
  obtain ⟨b,f,h,q⟩ := u
  refine ⟨h,q.trans (Nat.mul_le_mul_right _ (le_trans ?_ v))⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (Nat.le_floor f) j)


variable [Fintype D] {J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {b : OrthonormalBasis D ℝ E} {p q : D → ℝ}
  {r m n k i N : ℕ} {θ α β : ℕ → ℝ}

theorem test (g : Geometry (rel W s) J K r m ζ) (v : (m:ℝ)^30 * ε ≤ ζ) (h : 0 ≤ ε) :
    ε ≤ ζ := (le_mul_of_one_le_left h (one_le_pow₀
      (show (1:ℝ) ≤ m by linarith [g.big]))).trans v

theorem projection (a : Mask b p P) (g : Geometry (rel W s) J K r m ζ)
    (h : finrank ℝ P ≤ r) (u : 0 < n) :
    (Fintype.card D:ℝ)/2 + r/(n:ℝ) ≤ ∑ j, p j := by
  rw [TwoFrames.rank a,← finrank_eq_card_basis b.toBasis]
  have x : (r:ℝ)/n ≤ r :=
    div_le_self (by positivity) (by exact_mod_cast u : (1:ℝ) ≤ n)
  have y : (5:ℝ)*r ≤ finrank ℝ E := by exact_mod_cast g.room
  have z : (finrank ℝ P:ℝ) ≤ r := by exact_mod_cast h
  have t : (finrank ℝ P:ℝ)+finrank ℝ Pᗮ = finrank ℝ E := by
    exact_mod_cast P.finrank_add_finrank_orthogonal
  linarith

theorem epsilon (g : Geometry (rel W s) J K r m ζ) (b : OrthonormalBasis D ℝ E) (d : 0 < Fintype.card D) :
    (radius m)^2 ≤ 1/(Fintype.card D:ℝ) := by
  rw [← finrank_eq_card_basis b.toBasis]
  have p := g.big
  have v : (0:ℝ) < m := by linarith
  have t : radius m = 8/(m:ℝ) := by unfold radius; ring
  rw [t]
  calc
    _ ≤ 1/(m:ℝ) := by field_simp; linarith
    _ ≤ _ := by
      by_cases h : (0:ℝ) < finrank ℝ E
      · exact one_div_le_one_div_of_le h g.dim
      exfalso
      exact h (by exact_mod_cast (show 0 < finrank ℝ E by
        rw [finrank_eq_card_basis b.toBasis]
        exact d))

theorem stop (v : Mask b p P) (z : Stops (rel W) s k n r a P)
    (t₀ : Cell s t k) (u : 0 < n) (h : 0 ≤ η) (x : (Fintype.card D:ℝ)^2*η ≤ a) :
    FitSpectrum.Limit (Family b (pair W)) (t ×ˢ t) p η ((r:ℝ)/n) := by
  refine limited v ?_ h (direct W t x)
  intro H y d f
  have a := z _ t₀ _ y d f
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact_mod_cast a

theorem original (v : Mask b q Q) (g : Geometry (rel W s) J K r m ζ)
    (c : Captures (rel W s) id r a (radius m) Q) (u : a ≤ ζ)
    (w : 2*((Fintype.card D:ℝ)^2*η) ≤ a) (x : 0 ≤ η) :
    SingleCapture.Captures (Family b W) s q η ((radius m)^2) :=
  captured v c x (by unfold radius; positivity) g.hard u (double W s w)


theorem restricted (v : Mask b q Q)
    (geom : ∀ t, Cell s t k → Geometry (rel W t) J K r m ζ)
    (nest : ∀ t, Cell s t k → ∃ R : Submodule ℝ E,
      Q ≤ R ∧ Space (rel W t) J K r (cost m ε) R ∧ Captures (rel W t) id r ε (radius m) R)
    (u : ε ≤ ζ)
    (toll : (2*N+1)^(⌊1/a⌋₊^2) ≤ k)
    (w : let d : ℝ := Fintype.card D
      d^2*(2*|η|/(1/d^2)) ≤ ε) :
    AdaptedMask.Narrow q (Family b (pair W)) s N a η
      (Fintype.card D) ((radius m)^2) r (cost m ε) := by
  intro t h
  have l := cell h toll
  obtain ⟨R,o,y,c⟩ := nest t l
  obtain ⟨b',q',v',v₀⟩ := extend v o
  refine ⟨q',mixed b' b 1,Family b' (pair W),change v v',v₀.1,nested v' v₀ o,
    (loss v' v₀).trans (by exact_mod_cast y.rank),?_,?_⟩
  · exact fun i h => ⟨orthogonal _ _ _,conjugate _ _ _,
      almost v₀ (U:=pair W i) (y.fixed _ (member h))⟩
  exact captured v₀ c (by positivity) (by unfold radius; positivity) (geom t l).hard u
    (direct W t w)

variable {A : Type} [DecidableEq A] {X : Finset A} {h : ℕ}
  {G : Fin h → D → (X → D) → ℝ} {e u κ level₀ g ξ : ℝ}

theorem initial (v : Mask b p P) (geom : Geometry (rel W s) J K r m ζ)
    (w : Space (rel W s) J K r ξ P) (stop₀ : Stops (rel W) s k n r ε P)
    (o : 0 < n) (d₀ : (0:ℝ) < Fintype.card D)
    (raw : ScalarBody.Ordinary X p (Family b W) (Family b (pair W)) s G N a η
      (Fintype.card D) u κ)
    (toll : (2*N+1)^(⌊1/a⌋₊^1) ≤ k)
    (cap : (Fintype.card D:ℝ)^2*(2*|δ|/g) ≤ ε)
    (steps : (6*(Fintype.card D:ℝ)*ξ)^2 ≤ δ^2)
    (test : η^2 ≤ δ^2) (sz : 2*u ≤ Fintype.card D)
    (small : u*(Fintype.card D:ℝ)⁻¹ ≤ 1/16) (err : κ ≤ 1)
    (pos : 0 < level₀) (lower : (1/4:ℝ)^2 * κ < level₀) (pg : 0 < g)
    (level : let d : ℝ := Fintype.card D
      16*(d*(level₀+d*g)) ≤ e*a) :
    LocalSix.First X p (Family b W) (Family b (pair W)) s G N a η
      (Fintype.card D) ((r:ℝ)/n) e := by
  refine ⟨δ,u,κ,level₀,g,?_,test,sz,small,err,pos,lower,pg,?_,level⟩
  · refine ScalarBody.preliminary raw (fun i _ => orthogonal _ _ _) (relative b W s)
      v.1 small err d₀ rfl (projection v geom w.rank o) (η:=ξ) ?_ steps
    exact fun i h => almost v (U:=pair W i) (w.fixed _ (member h))
  exact fun t y => stop v stop₀ (cell y toll) o (by positivity) cap


structure Setup (W : I → Rot E) (l : Finset I)
    (J K : E →L[ℝ] E) (r m n k : ℕ) (θ α β : ℕ → ℝ) (ζ : ℝ)
    (i : ℕ) (s : Finset I) (P Q : Submodule ℝ E) (b : OrthonormalBasis D ℝ E)
    (p q : D → ℝ) : Prop where
  stages : Stages (rel W) l J K r m n k θ α β ζ
  index : i < n
  cell : Cell l s (k^i)
  start : Space (rel W s) J K r (θ i) P
  stop : Stops (rel W) s k n r (α i) P
  nested : P ≤ Q
  middle : Space (rel W s) J K r (cost m (α i)) Q
  cap : Captures (rel W s) id r (α i) (radius m) Q
  adapt : ∀ t, Cell s t k → ∃ R : Submodule ℝ E,
    Q ≤ R ∧ Space (rel W t) J K r (cost m (β i)) R ∧
      Captures (rel W t) id r (β i) (radius m) R
  first : Mask b p P
  second : Mask b q Q

theorem choose (D : Type) [Fintype D] (d : Fintype.card D = finrank ℝ E)
    (w : Stages (rel W) l J K r m n k θ α β ζ) :
    ∃ i s P Q, ∃ (b : OrthonormalBasis D ℝ E) (p q : D → ℝ),
      Setup W l J K r m n k θ α β ζ i s P Q b p q := by
  obtain ⟨i,j,s,u,P,Q,a,z,h,e,v,t⟩ := RankStage.both w
  obtain ⟨b,p,q,f,g⟩ := common D d h
  exact ⟨i,s,P,Q,b,p,q,w,j,u,a,z,h,e,v,t,f,g⟩

variable (v : Setup W l J K r m n k θ α β ζ i s P Q b p q)
include v

theorem here : Geometry (rel W s) J K r m ζ :=
  v.stages.geometry _ v.index.le _ v.cell

theorem there (a : Cell s t k) : Geometry (rel W t) J K r m ζ :=
  v.stages.geometry _ v.index _ (RankStage.next v.cell a)

theorem beta_nonneg : 0 ≤ β i := by
  refine le_trans ?_ (v.stages.second _ v.index)
  have a := v.stages.pos _ v.index
  unfold RankStage.cost
  positivity

theorem start_test : α i ≤ ζ :=
  test (here v) (RankStage.budget v.stages v.index) (v.stages.pos _ v.index)

theorem end_test : β i ≤ ζ :=
  test (here v) (v.stages.limit _ v.index) (beta_nonneg v)


open Join CutSlots SlotAction SamplingExpansion DirectSumList Doubling
open SlotSpectrum CellAction BeforeMask ThresholdCell AdaptedMask
open ProperCuts CoarseFit FitSpectrum MarginalRows MovingChoice

def One (W : I → Rot E) (s : Finset I) (b : OrthonormalBasis D ℝ E) (p : D → ℝ)
    (X : Finset A) (G : Fin h → D → (X → D) → ℝ)
    (N k : ℕ) (a η e ξ ε : ℝ) :=
  let d : ℝ := Fintype.card D
  ∃ δ u κ level₀ g : ℝ,
    ScalarBody.Ordinary X p (Family b W) (Family b (pair W)) s G N a η d u κ ∧
    (2*N+1)^(⌊1/a⌋₊^1) ≤ k ∧
    d^2*(2*|δ|/g) ≤ ε ∧ (6*d*ξ)^2 ≤ δ^2 ∧ η^2 ≤ δ^2 ∧
    2*u ≤ d ∧ u*d⁻¹ ≤ 1/16 ∧ κ ≤ 1 ∧
    0 < level₀ ∧ (1/4:ℝ)^2 * κ < level₀ ∧ 0 < g ∧ 16*(d*(level₀+d*g)) ≤ e*a

def Two (D : Type) [Fintype D] (N k : ℕ) (a η ε : ℝ) :=
  let d : ℝ := Fintype.card D
  (2*N+1)^(⌊1/a⌋₊^2) ≤ k ∧ d^2*(2*|η|/(1/d^2)) ≤ ε

theorem first (d : (0:ℝ) < Fintype.card D) (c : One W s b p X G N k a η e (θ i) (α i)) :
    LocalSix.First X p (Family b W) (Family b (pair W)) s G N a η
      (Fintype.card D) ((r:ℝ)/n) e := by
  obtain ⟨δ,u,κ,x,g,o,f,z,w,h,j,t,y,p,b,a,l⟩ := c
  exact initial v.first (here v) v.start v.stop v.stages.count d o f z w h j t y p b a l

theorem second (c : Two D N k a η (β i)) :
    Narrow q (Family b (pair W)) s N a η
      (Fintype.card D) ((radius m)^2) r (RankStage.cost m (β i)) :=
  restricted v.second (fun _ h => there v h) v.adapt (end_test v) c.1 c.2


open ShortRemainders
variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M]
  [Nonempty D] [DecidableEq D] [Fintype A] {ρ τ μ z d f y Y b₁ b₂ : ℝ}
  {T : (Option A → D) → ℝ} {H : ∀ X : Finset A, Fin h → D → (X → D) → ℝ}
  {B C : Finset A → ℝ}

theorem six (order : Fintype.card A = 5) (t : normSq T ≤ 1)
    (support : Support p T) (u : ∀ j ∈ s, Shift (Family b W j) T δ)
    (hn : 0 < N) (hb : ∀ X, 0 < B X) (hg : ∀ X, 0 < C X)
    (low1 : ∀ X : Finset A, X.card = 1 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₁)
    (low2 : ∀ X : Finset A, X.card = 2 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₂)
    (one : ∀ X : Finset A, X.card = 1 → One W s b p X (H X) N k (B X)
      (ThresholdCell.error X D N δ (C X)) e (θ i) (α i))
    (axes : ∀ X : Finset A, X.card = 1 → ∀ j, mass (H X j) ≤ 1)
    (two : ∀ X : Finset A, X.card = 2 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) (β i))
    (eq : d = Fintype.card D) (test : 2*(d^2*(2*|δ|/(1/d^2))) ≤ α i)
    (pairs : Sizes T 2 z)
    (hf : 0 < f) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (term1 : 2*(2*e+20*((r:ℝ)/n)/d+8*((h:ℝ)*z)) ≤ y)
    (term2 : 4*(f+3*((r:ℝ)*(4/d))) ≤ y)
    (price1 : w M * b₁ ≤ Y) (price2 : w M ^ 2 * b₂ ≤ Y)
    (hm : w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : ShortRemainders.cost M D y z Y ≤ ρ)
    (spare : d*charge (2/(Fintype.card M:ℝ)) (d^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ X : Finset A, X.card = 2 ∧ Escape M X (Family b (pair W)) s N
        (B X) (ThresholdCell.error X D N δ (C X)) (RankStage.cost m (β i)) (4/d) f ρ τ μ := by
  subst d
  have nn : 0 ≤ RankStage.cost m (β i) := by
    have h := beta_nonneg v
    unfold RankStage.cost
    positivity
  refine LocalSix.six order t v.second.1 support (fun j _ => TwoFrames.orthogonal b b (W j)) u
    hn hb hg low1 low2 (fun X x => first v (by positivity) (one X x)) axes ?_
    pairs (relative b W s) rfl (sq_nonneg (radius m))
    (epsilon (here v) b Fintype.card_pos) (fun X x => second v (two X x)) nn
    hf (by positivity) he hz hy hY h₁ h₂ term1 term2 price1 price2 hm hρ hτ budget spare pad
  exact original v.second (here v) v.cap (start_test v) test (by positivity)
end Growth.Letters
end

/- Conversion between an operator and its array in independent
   orthonormal bases. Rank errors give the required least-squares
   definition of a near low-rank matrix. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.Coordinates
open Finset Module Submodule InnerProductSpace TwoFrames
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join LinkRotation VariableRank CoarseFit
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 350000

variable {E A B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] [Fintype B] {T S : E →L[ℝ] E} {a : ℝ}

def arr (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T : E →L[ℝ] E) (i : A) (j : B) := ⟪b i,T (c j)⟫

theorem parseval (b : OrthonormalBasis A ℝ E) (x : E) :
    (∑ i, ⟪b i,x⟫^2) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [sq,real_inner_comm x]

theorem dot (b : OrthonormalBasis A ℝ E) (x : A → ℝ) :
    ‖coord b x‖^2 = ∑ i, x i^2 := by
  simp only [← real_inner_self_eq_norm_sq,TwoFrames.dot,sq (x _)]

theorem apply_sq (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T : E →L[ℝ] E) (x : B → ℝ) :
    (∑ i, (∑ j, arr b c T i j * x j)^2) = ‖T (coord c x)‖^2 := by
  rw [← parseval b]
  exact sum_congr rfl fun i _ => by
    rw [TwoFrames.coord,map_sum,inner_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [map_smul,real_inner_smul_right,mul_comm];rfl

theorem bound (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (f : Cut (arr b c T) (a^2)) (u : 0 ≤ a) : ‖T‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ u ?_
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  have y := f fun j => ⟪c j,x⟫
  rwa [apply_sq,expand,parseval,← mul_pow] at y

theorem row_sum (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T : E →L[ℝ] E) :
    mass (arr b c T) = ∑ j, ‖T (c j)‖^2 := by
  rw [mass,sum_comm]
  exact sum_congr rfl fun j _ => parseval b (T (c j))

variable [FiniteDimensional ℝ E]

theorem of_array (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (X : A → B → ℝ) : ∃ T : E →L[ℝ] E, arr b c T = X := by
  let f := c.toBasis.constr ℝ (fun j => coord b (fun i => X i j))
  refine ⟨f.toContinuousLinearMap,?_⟩
  funext i j
  change ⟪b i,f (c.toBasis j)⟫ = X i j
  rw [show f (c.toBasis j) = coord b (fun i => X i j) by simp [f],component]

theorem energy (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T : E →L[ℝ] E) : mass (arr b c T) = ‖vec T‖^2 :=
  (row_sum b c T).trans (vec_norm c T).symm

theorem small (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T : E →L[ℝ] E) : ‖T‖ ≤ ‖vec T‖ :=
  bound b c (by rw [← energy b c];exact cut_all _) (norm_nonneg _)

theorem flat (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (d : (0:ℝ) < finrank ℝ E) (h : Scaled T) :
    Cut (arr b c T) ((finrank ℝ E:ℝ)⁻¹ * mass (arr b c T)) := by
  intro x
  rw [apply_sq,← dot c x,energy]
  have v := pow_le_pow_left₀ (by positivity) h.hs 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at v
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (coord c x)) 2).trans ?_
  rw [mul_pow,← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ d).mpr (by rwa [mul_comm])) (sq_nonneg _)


omit [FiniteDimensional ℝ E] in
theorem subtract (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (T S : E →L[ℝ] E) : sub (arr b c T) (arr b c S) = arr b c (T-S) := by
  funext i j
  simp [arr,sub,inner_sub_right]

theorem near (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    {r : ℕ} (f : RankError T r a) :
    Near (arr b c T) r ((finrank ℝ E:ℝ)*a^2) := by
  obtain ⟨P,Y,t,y,h⟩ := f
  let e := stdOrthonormalBasis ℝ P
  let V (i : Fin (finrank ℝ P)) (j : A) := ⟪b j,(e i : E)⟫
  let R (i : Fin (finrank ℝ P)) (j : B) := ⟪(e i : E),Y (c j)⟫
  refine ⟨finrank ℝ P,V,R,by exact_mod_cast t,?_,?_⟩
  · intro i j
    have z := b.sum_inner_mul_inner (e i : E) (e j : E)
    have w : ⟪(e i : E),(e j : E)⟫ = diag i j := orthonormal_iff_ite.mp e.orthonormal i j
    refine (sum_congr rfl ?_).trans (z.trans w)
    intro k _
    rw [real_inner_comm (b k) (e i : E)]
  have x (j : B) : (∑ i, R i j • (e i : E)) = Y (c j) := by
    have w := congrArg P.subtype (e.sum_repr' ⟨Y (c j),y _⟩)
    rw [map_sum] at w
    simp_rw [map_smul] at w
    exact w
  have w : approx V R = arr b c Y := by
    funext i j
    rw [arr,← x j,inner_sum]
    exact sum_congr rfl (fun k _ => by rw [real_inner_smul_right,mul_comm])
  change mass (sub (arr b c T) (approx V R)) ≤ _
  rw [w,subtract,energy]
  exact (vec_bound _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))


omit [FiniteDimensional ℝ E] in
theorem turn (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (U : Rot E) (T : E →L[ℝ] E) :
    rotate (matrix b U) (matrix c U) (arr b c T) = arr b c (op U * T * op U⁻¹) := by
  funext i j
  rw [LinkRotation.form,sum_comm]
  change _ = ⟪b i,U (T (U.symm (c j)))⟫
  conv_rhs =>
    rw [← c.sum_repr' (U.symm (c j)),map_sum,map_sum,inner_sum]
  apply sum_congr rfl
  intro l _
  have f : ⟪c l,U.symm (c j)⟫ = ⟪c j,U (c l)⟫ := by
    rw [← U.inner_map_map (c l) (U.symm (c j)),U.apply_symm_apply,real_inner_comm]
  rw [map_smul,map_smul,real_inner_smul_right,f]
  conv_rhs =>
    rw [← b.sum_repr' (T (c l)),map_sum,inner_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,real_inner_smul_right]
  unfold TwoFrames.matrix mixed arr
  ring

omit [FiniteDimensional ℝ E] in
theorem fixed (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (U : Rot E) (f : T * op U = op U * T) :
    rotate (matrix b U) (matrix c U) (arr b c T) = arr b c T := by
  rw [turn,← f,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem error (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (U : Rot E) (v : 0 ≤ a)
    (f : mass (sub (arr b c T) (rotate (matrix b U) (matrix c U) (arr b c T))) ≤ a^2) :
    commError T U ≤ a := by
  rw [turn,subtract,energy] at f
  rw [commError_as_conjugate]
  exact (small b c _).trans (le_of_sq_le_sq f v)
end Growth.Coordinates
end

/- The normalized scalar axes and the least-squares error on a
   compressed relative alphabet. The zero and complex degeneracies
   are accounted for by the dimension of pairSpace. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScalarAxes
open Finset Module Submodule InnerProductSpace TwoFrames Coordinates
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join LinkRotation VariableRank CoarseFit ScalarBody
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 355000

variable {E A B I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype A] [Fintype B]
  {T S J K : E →L[ℝ] E} {W : I → Rot E} {l : Finset I}
  {r : ℕ} {a : ℝ}

def axes (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (J K : E →L[ℝ] E) (i : UnitIndex J K) :=
  arr b c (mat (unitTensor J K i))

theorem norm (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (i : UnitIndex J K) : mass (axes b c J K i) = 1 := by
  rw [axes,Coordinates.energy,vec_mat,unit_norm,one_pow]

theorem representation (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (h : vec S ∈ pairSpace J K) :
    ∃ x : UnitIndex J K → ℝ, combine (axes b c J K) x = arr b c S ∧
      (∑ i, x i ^ 2) = mass (arr b c S) := by
  let v : pairSpace J K := ⟨vec S,h⟩
  let e := stdOrthonormalBasis ℝ (pairSpace J K)
  let f := fun i => ⟪e i,v⟫
  have m : ∑ i, f i • unitTensor J K i = vec S := by
    have x := congrArg (pairSpace J K).subtype (e.sum_repr' v)
    rw [map_sum] at x
    simp_rw [map_smul] at x
    exact x
  have u : ∑ i, f i • mat (unitTensor J K i) = S := by
    rw [← mat_vec S,← m,map_sum]
    simp_rw [map_smul]
  refine ⟨f,?_,?_⟩
  · funext i j
    conv_rhs =>
      rw [arr,← u,sum_apply,inner_sum]
    apply sum_congr rfl
    intro k _
    rw [smul_apply,real_inner_smul_right,mul_comm]
    rfl
  rw [Coordinates.energy]
  exact parseval e v

theorem decompose (h : BGT.Gap.Power.Rotations.Fits T J K r a) (z : ScalarList J K) :
    ∃ S : E →L[ℝ] E, vec S ∈ pairSpace J K ∧ Scaled S ∧
      (∀ U : Rot E, J*op U = op U*J → K*op U = op U*K → S*op U = op U*S) ∧
      RankError (T-S) (8*r) (4*a) := by
  obtain ⟨w,x,y,v,h⟩ := h
  refine ⟨_,⟨(w,x,y,v),rfl⟩,z.scaled w x y v,?_,h⟩
  intro U j k
  have c : J*K*op U = op U*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,c,j,k]


theorem full (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ E)
    (d : (0:ℝ) < finrank ℝ E)
    (z : ScalarList J K)
    (cj : Central l W J) (ck : Central l W K)
    (f : BGT.Gap.Power.Rotations.Fits T J K r a) :
    Full (axes b c J K) (arr b c T) l (TwoFrames.Family b W) (TwoFrames.Family c W)
      (finrank ℝ E) (8*r) ((finrank ℝ E:ℝ)*(4*a)^2) := by
  obtain ⟨S,h,v,u,y⟩ := decompose f z
  obtain ⟨x,w,bill⟩ := representation b c h
  refine ⟨x,?_⟩
  dsimp only
  rw [w,subtract]
  refine ⟨Coordinates.flat b c d v,bill.le,?_,?_⟩
  · exact fun i hi => Coordinates.fixed b c (W i) (u _ (cj _ hi) (ck _ hi))
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using Coordinates.near b c y


open SlotAction CutSlots ThresholdCell RepeatedInput CellAction

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {U : I → Rot E}
  {t : Finset I} {Y : (Option Ω → A) → ℝ} {δ ε : ℝ}

def constant (Ω : Type) [Unique Ω] (A : Type) : A ≃ (Ω → A) where
  toFun x _ := x
  invFun f := f default
  left_inv _ := rfl
  right_inv f := funext fun i => congrArg f (Subsingleton.elim default i)

def cols (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Unique Ω] (b : OrthonormalBasis A ℝ E) :=
  b.reindex (constant Ω A)

omit [FiniteDimensional ℝ E] in
theorem single (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Unique Ω]
    (b : OrthonormalBasis A ℝ E) (U : Rot E) :
    box Ω (TwoFrames.matrix b U) = TwoFrames.matrix (cols Ω b) U := by
  funext i j
  rw [box,Fintype.prod_unique]
  simp only [TwoFrames.matrix,mixed,cols,OrthonormalBasis.reindex_apply]
  rfl

def Allowed (t : Finset I) (U : I → Rot E) (J K : E →L[ℝ] E) (r : ℕ) (ε a : ℝ) :=
  ∀ T, Controlled (t ×ˢ t) (Letters.pair U) T ε →
    BGT.Gap.Power.Rotations.Fits T J K r a

theorem convert [Unique Ω] (b : OrthonormalBasis A ℝ E)
    (d : (0:ℝ) < finrank ℝ E)
    (z : ScalarList J K)
    (cj : Central (t ×ˢ t) (Letters.pair U) J)
    (ck : Central (t ×ˢ t) (Letters.pair U) K)
    (h : Allowed t U J K r ε a)
    (one : normSq Y ≤ 1) (f : Steady (TwoFrames.Family b U) t Y δ)
    (x : |δ| ≤ ε) :
    Full (axes b (cols Ω b) J K) (view Y) (t ×ˢ t) (TwoFrames.Family b (Letters.pair U))
      (parallel Ω (TwoFrames.Family b (Letters.pair U)))
      (finrank ℝ E) (8*r) ((finrank ℝ E:ℝ)*(4*a)^2) := by
  let c := cols Ω b
  obtain ⟨T,w⟩ := of_array b c (view Y)
  have u : parallel Ω (TwoFrames.Family b (Letters.pair U)) =
      TwoFrames.Family c (Letters.pair U) := funext fun i => single Ω b (Letters.pair U i)
  rw [← w,u]
  refine full b c d z cj ck (h T ⟨?_,?_⟩)
  · refine (Coordinates.small b c T).trans (le_of_sq_le_sq ?_ (by norm_num))
    rw [← Coordinates.energy b c,w,CoarseFit.size,one_pow]
    exact one
  intro i l
  obtain ⟨v,y⟩ := mem_product.mp l
  have j := CoarseFit.move (f _ ⟨i.1,v,i.2,y,TwoFrames.relative b U t i.1 v i.2 y⟩)
  rw [← w,single] at j
  exact (Coordinates.error b c (Letters.pair U i) (abs_nonneg δ)
    (by rw [sq_abs]; exact j)).trans x


variable {S₀ : Type} [DecidableEq S₀] {N : ℕ} {s : Finset I} {p : A → ℝ}

omit [FiniteDimensional ℝ E] in
theorem central (h : Central s U J) (u : t ⊆ s) :
    Central (t ×ˢ t) (Letters.pair U) J := by
  intro i z
  obtain ⟨f,g⟩ := mem_product.mp z
  exact h.rebase u f _ g

theorem ordinary (b : OrthonormalBasis A ℝ E) (d : (0:ℝ) < finrank ℝ E)
    (z : ScalarList J K) (cj : Central s U J) (ck : Central s U K)
    (a₁ δ : Finset S₀ → ℝ)
    (h : ∀ X : Finset S₀, X.card = 1 → ∀ t, Allow s t N (a₁ X) 1 → Allowed t U J K r ε a)
    (x : ∀ X : Finset S₀, X.card = 1 → |δ X| ≤ ε) :
    ∃ H : ∀ X : Finset S₀, UnitIndex J K → A → (X → A) → ℝ,
      ∀ X : Finset S₀, X.card = 1 → (∀ i, mass (H X i) ≤ 1) ∧
        Ordinary X p (TwoFrames.Family b U) (TwoFrames.Family b (Letters.pair U))
          s (H X) N (a₁ X) (δ X) (Fintype.card A) (8*r) ((Fintype.card A:ℝ)*(4*a)^2) := by
  refine Classical.axiomOfChoice
    (β:=fun X : Finset S₀ => UnitIndex J K → A → (X → A) → ℝ)
    (r:=fun X H => X.card = 1 → (∀ i, mass (H i) ≤ 1) ∧
        Ordinary X p (TwoFrames.Family b U) (TwoFrames.Family b (Letters.pair U))
          s (H) N (a₁ X) (δ X) (Fintype.card A) (8*r) ((Fintype.card A:ℝ)*(4*a)^2)) ?_
  intro X
  by_cases g : X.card = 1
  · let _ : Unique X := Classical.choice
      (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using g : Fintype.card X = 1))
    refine ⟨axes b (cols X b) J K,fun _ => ⟨fun i => (norm _ _ i).le,?_⟩⟩
    intro t w Y _ j _ v
    have u : t ⊆ s := w.choose_spec.2.1
    have e := convert b d z (central cj u) (central ck u) (h X g _ w) j v (x X g)
    rw [finrank_eq_card_basis b.toBasis] at e
    exact e
  exact ⟨0,fun y => (g y).elim⟩
end Growth.ScalarAxes
end

/- The scalar-block and no-splitting hypotheses used by the public
   proof give the local geometry and all first-step approximations
   on the very same relative letters. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BlockRun
open Finset Module Submodule InnerProductSpace TwoFrames Letters
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open ScalarAxes
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 355000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : I → Rot E} {l t s : Finset I}
  {J K : E →L[ℝ] E} {r m n k w i : ℕ} {a z ε ζ : ℝ}

structure System (l : Finset I) (W : I → Rot E) (J K : E →L[ℝ] E)
    (r w : ℕ) (ζ ε a : ℝ) : Prop where
  jk : ScalarList J K
  cj : Central l W J
  ck : Central l W K
  hard : ∀ t, RankStage.Cell l t w → Rigid (rel W t) (fun U => op U) r ζ
  scalar : ∀ t, RankStage.Cell l t w → Allowed t W J K r ε a

section FromScalar
variable [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {A : I → Rot F} {L R : E →ₗᵢ[ℝ] F} {u : Finset I} {τ : ℝ} {h : ℕ}
  {p : Stages (finrank ℝ F) r τ}

omit [FiniteDimensional ℝ F] in
theorem keep (x : RankStage.Cell l t (2^w)) (A : I → Rot F) :
    price l A (-1) ≤ 2^w * price t A (-1) := by
  rw [Front.price_labels,Front.price_labels]
  exact x.2

theorem system (b : ScalarBlock u A w (-1) p h l W L R J K)
    (stable : NoSplitAfter u A r (3*w) (-1) τ) (dim : 3*r ≤ finrank ℝ F) (ne : l.Nonempty) :
    System l W J K r (2^w) (τ-4*p.track h) (p.test h) p.error := by
  have stay (t : Finset I) (x : RankStage.Cell l t (2^w)) : t.Nonempty := by
    apply card_pos.mp
    by_contra! z
    have c := keep x A
    rw [Front.price_labels,Front.price_labels,show t.card = 0 by omega,mul_zero] at c
    exact (card_pos.mpr ne).not_ge c
  refine ⟨b.units,b.left,b.right,?_,?_⟩
  · intro t x P f
    obtain ⟨j,y⟩ := stay _ x
    exact (b.test stable dim x.1 (keep x A) y).hard P
      (fun i a => f (Letters.pair W (j,i)) (Letters.member (mem_product.mpr ⟨y,a⟩)))
  intro t x T f
  obtain ⟨j,y⟩ := stay _ x
  exact b.scalar _ x.1 (keep x A) j y T
    ⟨f.bound,fun i a => f.fixed (j,i) (mem_product.mpr ⟨y,a⟩)⟩

end FromScalar


structure Schedule (d r w m n k : ℕ) (θ α β : ℕ → ℝ) (ζ : ℝ) : Prop where
  room : 5*r ≤ d
  big : 80000 ≤ (m:ℝ)
  dim : (d:ℝ) ≤ m
  price : k^n ≤ w
  count : 0 < n
  step : 0 < k
  start : 0 ≤ θ 0
  pos : ∀ i, i < n → 0 ≤ α i
  tests : ∀ i, i < n → θ i ≤ α i
  delay : ∀ i, i < n → RankStage.cost m (α i) ≤ θ (i+1)
  second : ∀ i, i < n → RankStage.cost m (α i) ≤ β i
  limit : ∀ i, i < n → (m:ℝ)^30 * β i ≤ ζ

variable {θ α β : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem cheap (h : Schedule (finrank ℝ E) r w m n k θ α β ζ)
    (y : i ≤ n) (x : RankStage.Cell l s (k^i)) : RankStage.Cell l s w :=
  ⟨x.1,x.2.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right h.step y).trans h.price))⟩

theorem stages (g : System l W J K r w ζ ε a)
    (h : Schedule (finrank ℝ E) r w m n k θ α β ζ) :
    RankStage.Stages (rel W) l J K r m n k θ α β ζ := by
  refine ⟨Letters.mono W,h.count,h.step,h.start,h.pos,h.tests,h.delay,h.second,h.limit,?_⟩
  intro i y s x
  have j := ScalarAxes.central g.cj x.1
  have u := ScalarAxes.central g.ck x.1
  refine ⟨g.jk,?_,?_,g.hard _ (cheap h y x),h.room,h.big,h.dim⟩
  · intro U v
    obtain ⟨i,f,rfl⟩ := Finset.mem_image.mp v
    exact j _ f
  intro U v
  obtain ⟨i,f,rfl⟩ := Finset.mem_image.mp v
  exact u _ f

variable {D : Type} [Fintype D] {P Q : Submodule ℝ E} {b : OrthonormalBasis D ℝ E}
  {p q : D → ℝ}

theorem start (D : Type) [Fintype D] (d : Fintype.card D = finrank ℝ E)
    (g : System l W J K r w ζ ε a)
    (h : Schedule (finrank ℝ E) r w m n k θ α β ζ) :
    ∃ i s P Q, ∃ (b : OrthonormalBasis D ℝ E) (p q : D → ℝ),
      Setup W l J K r m n k θ α β ζ i s P Q b p q :=
  Letters.choose D d (stages g h)


open Join CutSlots SlotAction SamplingExpansion DirectSumList Doubling
open SlotSpectrum CellAction BeforeMask ThresholdCell AdaptedMask
open ProperCuts MarginalRows MovingChoice ShortRemainders

def Price (d : ℝ) (N k r : ℕ) (b η e a ε ξ δ : ℝ) :=
  let u : ℝ := 8*r
  let κ := d*(4*a)^2
  (2*N+1)^(⌊1/b⌋₊^1) ≤ k ∧ |η| ≤ ε ∧
  ∃ t x g : ℝ, d^2*(2*|t|/g) ≤ δ ∧ (6*d*ξ)^2 ≤ t^2 ∧ η^2 ≤ t^2 ∧
    2*u ≤ d ∧ u*d⁻¹ ≤ 1/16 ∧ κ ≤ 1 ∧
    0 < x ∧ (1/4:ℝ)^2 * κ < x ∧ 0 < g ∧ 16*(d*(x+d*g)) ≤ e*b

variable {A : Type} [DecidableEq A] {N : ℕ} {e : ℝ}

theorem tests (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q)
    (hd : (0:ℝ) < finrank ℝ E) (hw : k^n ≤ w)
    (B δ : Finset A → ℝ)
    (price : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r
      (B X) (δ X) e a ε (θ i) (α i)) :
    ∃ H : ∀ X : Finset A, UnitIndex J K → D → (X → D) → ℝ,
      ∀ X : Finset A, X.card = 1 → (∀ j, mass (H X j) ≤ 1) ∧
        One W s b p X (H X) N k (B X) (δ X) e (θ i) (α i) := by
  have z (X : Finset A) (c : X.card = 1) (t : Finset I) (h : Allow s t N (B X) 1) :
      Allowed t W J K r ε a := by
    have f := RankStage.next v.cell (Letters.cell h (price X c).1)
    exact g.scalar t ⟨f.1,f.2.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right v.stages.room v.index).trans hw))⟩
  obtain ⟨H,h⟩ := ordinary b hd g.jk
    (s:=s) (p:=p) (fun j y => g.cj j (v.cell.1 y))
    (fun j y => g.ck j (v.cell.1 y)) B δ z (fun X c => (price X c).2.1)
  refine ⟨H,?_⟩
  intro X c
  obtain ⟨x,_,t,u,g',w⟩ := price X c
  exact ⟨(h X c).1, t,8*r,_,u,g',(h X c).2,x,w⟩


open ShortRemainders
variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M]
  [Nonempty D] [DecidableEq D] [Fintype A] {ρ τ μ δ d f y Y b₁ b₂ : ℝ}
  {T : (Option A → D) → ℝ}
  {B C : Finset A → ℝ}

theorem six (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q) (hw : k^n ≤ w)
    (order : Fintype.card A = 5) (t : normSq T ≤ 1)
    (support : Support p T) (u : ∀ j ∈ s, Shift (Family b W j) T δ)
    (hn : 0 < N) (hb : ∀ X, 0 < B X) (hg : ∀ X, 0 < C X)
    (low1 : ∀ X : Finset A, X.card = 1 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₁)
    (low2 : ∀ X : Finset A, X.card = 2 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₂)
    (one : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε (θ i) (α i))
    (two : ∀ X : Finset A, X.card = 2 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) (β i))
    (eq : d = Fintype.card D) (test : 2*(d^2*(2*|δ|/(1/d^2))) ≤ α i)
    (pairs : Sizes T 2 z)
    (hf : 0 < f) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (term1 : 2*(2*e+20*((r:ℝ)/n)/d+8*(4*z)) ≤ y)
    (term2 : 4*(f+3*((r:ℝ)*(4/d))) ≤ y)
    (price1 : ShortRemainders.w M * b₁ ≤ Y) (price2 : ShortRemainders.w M ^ 2 * b₂ ≤ Y)
    (hm : ShortRemainders.w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : ShortRemainders.cost M D y z Y ≤ ρ)
    (spare : d*charge (2/(Fintype.card M:ℝ)) (d^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ X : Finset A, X.card = 2 ∧ Escape M X (Family b (Letters.pair W)) s N
        (B X) (ThresholdCell.error X D N δ (C X)) (RankStage.cost m (β i)) (4/d) f ρ τ μ := by
  have hd : (0:ℝ) < finrank ℝ E := by rw [finrank_eq_card_basis b.toBasis]; positivity
  obtain ⟨H,h⟩ := tests g v hd hw B (fun X => ThresholdCell.error X D N δ (C X)) one
  refine Letters.six v order t support u hn hb hg low1 low2
    (fun X c => (h X c).2) (fun X c => (h X c).1) two eq test pairs hf he hz
    hy hY h₁ h₂ ?_ term2 price1 price2 hm hρ hτ budget spare pad
  refine le_trans ?_ term1
  have rank : (finrank ℝ (pairSpace J K):ℝ) ≤ 4 := by exact_mod_cast pair_dim J K
  gcongr
end Growth.BlockRun
end

/- A spectral floor on a large subspace, before and after
   sampling. The small space discarded after sampling is chosen
   once, independently of the later turns. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralFloor
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 340000

variable {E X Y I D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype X] [Fintype Y] [Fintype D]
  {T : E →L[ℝ] E} {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {s : Finset D} {x : E} {θ t ε ζ g : ℝ} {v : X → E} {w : Y → E}

def form (v : X → E) (x : E) := ∑ i, ⟪v i,x⟫^2

def Above (v : X → E) (P : Submodule ℝ E) (θ : ℝ) :=
  ∀ x ∈ Pᗮ, θ*‖x‖^2 ≤ form v x

def Below (v : X → E) (P : Submodule ℝ E) (θ : ℝ) :=
  ∀ x ∈ P, form v x ≤ θ*‖x‖^2

def Spread (v : X → E) (r : ℕ) (t : ℝ) :=
  ∀ P : Submodule ℝ E, finrank ℝ P ≤ r → t < ∑ i, ‖Pᗮ.starProjection (v i)‖^2

omit [FiniteDimensional ℝ E] in
theorem eval (d : Diagonal b T a) (x : E) :
    ⟪T x,x⟫ = ∑ i, a i * ⟪b i,x⟫^2 := by
  conv_lhs => lhs; rw [← b.sum_repr' x,map_sum]
  rw [sum_inner]
  exact sum_congr rfl fun i _ => by rw [map_smul,d.eval,real_inner_smul_left,real_inner_smul_left];ring

omit [FiniteDimensional ℝ E] in
theorem gone (h : x ∈ (axis b s)ᗮ) {i : D} (y : i ∈ s) :
    ⟪b i,x⟫ = 0 := h _ (subset_span ⟨⟨i,y⟩,rfl⟩)

theorem absent (h : x ∈ axis b s) {i : D} (y : i ∉ s) :
    ⟪b i,x⟫ = 0 := by
  have a : b i ∈ (axis b s)ᗮ := by
    rw [← starProjection_apply_eq_zero_iff,axis_proj,ite_eq_right y,zero_smul]
  rw [real_inner_comm]
  exact a x h

theorem above (d : Diagonal b (mat (raw v)) a)
    (lo : ∀ i ∉ s, θ ≤ a i) : Above v (axis b s) θ := by
  intro x h
  rw [form,← raw_energy,eval d,← Coordinates.parseval b,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases y : i ∈ s
  · simp [gone h y]
  exact mul_le_mul_of_nonneg_right (lo i y) (sq_nonneg _)

theorem below (d : Diagonal b (mat (raw v)) a)
    (hi : ∀ i ∈ s, a i ≤ θ) : Below v (axis b s) θ := by
  intro x h
  rw [form,← raw_energy,eval d,← Coordinates.parseval b,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases y : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hi i y) (sq_nonneg _)
  simp [absent h y]


variable {P H Q : Submodule ℝ E} {r : ℕ} {L : Finset I} {W : I → Rot E}

theorem out (b : OrthonormalBasis D ℝ E) (v : X → E) (P : Submodule ℝ E) :
    ∑ j, ‖P.starProjection (v j)‖^2 = ∑ i, form v (P.starProjection (b i)) := by
  simp_rw [← Coordinates.parseval b,form]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← inner_starProjection_left_eq_right,real_inner_comm]

theorem trace (h : Below v P t) (p : 0 ≤ t) :
    ∑ j, ‖P.starProjection (v j)‖^2 ≤ (finrank ℝ E:ℝ)*t := by
  let b := stdOrthonormalBasis ℝ E
  rw [out b]
  have w (i : Fin (finrank ℝ E)) (_ : i ∈ univ) : form v (P.starProjection (b i)) ≤ t := by
    refine (h _ (P.starProjection_apply_mem _)).trans (mul_le_of_le_one_right p ?_)
    have f := P.norm_starProjection_apply_le (b i)
    rw [b.orthonormal.norm_eq_one] at f
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) f 2
  simpa using sum_le_sum w

theorem alternative (v : X → E) (θ : ℝ) (p : 0 < g)
    (f : Fixed L W (mat (raw v)) ε) :
    ∃ P : Submodule ℝ E, Above v P θ ∧ Below v P (θ+(finrank ℝ E:ℝ)*g) ∧
      Fixed L W P.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*ε)) := by
  obtain ⟨b,a,d⟩ := exists_diagonal (raw_symm v)
  obtain ⟨x,y,u,z⟩ := empty_bin (fun i => a i-θ) p
  rw [Fintype.card_fin] at u
  let s := univ.filter fun i => a i-θ ≤ x
  have lo (i) (h : i ∈ s) : a i-θ ≤ x := (mem_filter.mp h).2
  have hi (i) (h : i ∉ s) : x+g ≤ a i-θ :=
    (z i).resolve_left (fun k => h (mem_filter.mpr ⟨mem_univ _,k⟩))
  have sep : Separated s a g := by
    intro i h j k
    exact (by linarith [lo i h,hi j k] : g ≤ -(a i-a j)).trans (neg_le_abs _)
  refine ⟨axis b s,above d (fun i h => by linarith [hi i h]),
    below d (fun i h => by linarith [lo i h]),?_⟩
  intro i h
  have e := d.cut (X:=op (W i)) sep p (f i h)
  rwa [Fintype.card_fin] at e

theorem initial (h : Spread v r ((finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g)))
    (p : 0 < g) (z : 0 ≤ θ) (f : Fixed L W (mat (raw v)) ε)
    (hard : Rigid L (fun i => op (W i)) r ζ)
    (x : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ ζ) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧ Above v P θ := by
  obtain ⟨P,a,b,c⟩ := alternative v θ p f
  refine ⟨P,?_,a⟩
  rcases hard P (fun i y => (c i y).trans x) with t|t
  · exact t.le
  have j := h Pᗮ t.le
  have e : Below v Pᗮᗮ (θ+(finrank ℝ E:ℝ)*g) := by rwa [orthogonal_orthogonal]
  exact (j.not_ge (trace e (by positivity))).elim


def Floor (v : X → E) (P : Submodule ℝ E) (t : ℝ) :=
  ∀ x, t * ‖Pᗮ.starProjection x‖^2 ≤ form v x

theorem floor_bound (d : Diagonal b (mat (raw w)) a)
    (h : ∀ i ∉ s, t ≤ a i) : Floor w (axis b s) t := by
  intro x
  rw [form,← raw_energy,eval d,← Coordinates.parseval b,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have n : 0 ≤ a i := by
    have y := raw_energy w (b i)
    rw [d.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
        one_pow,mul_one] at y
    rw [y]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [← inner_starProjection_left_eq_right,
    show (axis b s)ᗮ.starProjection = 1-(axis b s).starProjection from
      (axis b s).starProjection_orthogonal,sub_apply,axis_proj]
  by_cases j : i ∈ s
  · simp [j,mul_nonneg n (sq_nonneg _)]
  simpa [j] using mul_le_mul_of_nonneg_right (h i j) (sq_nonneg ⟪b i,x⟫)

theorem split (w : Y → E) (t : ℝ) :
    ∃ P : Submodule ℝ E, Floor w P t ∧ Below w P t := by
  obtain ⟨b,a,d⟩ := exists_diagonal (raw_symm w)
  let s := univ.filter fun i => a i ≤ t
  refine ⟨axis b s,floor_bound d ?_,below d (fun i h => (mem_filter.mp h).2)⟩
  exact fun i h => le_of_not_gt fun y => h (mem_filter.mpr ⟨mem_univ _,y.le⟩)

def Compared (v : X → E) (w : Y → E) (Q : Submodule ℝ E) (ρ : ℝ) :=
  ∀ (k : ℕ) (u : Fin k → E) (θ t : ℝ), Orthonormal ℝ u →
    (∀ j, u j ∈ Qᗮ) → (∀ j, θ ≤ form v (u j)) → (∀ j, form w (u j) ≤ t) →
    (k:ℝ)*(θ-t) ≤ 2*ρ

variable {ρ : ℝ}

theorem intersect (h : Compared v w Q ρ) (p : Above v P θ) (s : Below w H t) :
    (finrank ℝ ↥(H ⊓ (P ⊔ Q)ᗮ):ℝ)*(θ-t) ≤ 2*ρ := by
  let J := H ⊓ (P ⊔ Q)ᗮ
  let b := stdOrthonormalBasis ℝ J
  let u := fun j => (b j : E)
  have o : Orthonormal ℝ u := orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp b.orthonormal)
  have e (j) : u j ∈ H ∧ u j ∈ Pᗮ ∧ u j ∈ Qᗮ := by
    have a : u j ∈ H ⊓ (P ⊔ Q)ᗮ := (b j).prop
    rw [← inf_orthogonal] at a
    exact a
  refine h _ u θ t o (fun j => (e j).2.2) ?_ ?_
  · intro j
    simpa only [o.norm_eq_one,one_pow,mul_one] using p _ (e j).2.1
  intro j
  simpa only [o.norm_eq_one,one_pow,mul_one] using s _ (e j).1


theorem after (h : Compared v w Q ρ) (p : Above v P θ) (e : t < θ) :
    ∃ H : Submodule ℝ E, Floor w H t ∧
      (finrank ℝ H:ℝ) ≤ (finrank ℝ P:ℝ)+finrank ℝ Q+2*ρ/(θ-t) := by
  obtain ⟨H,u,s⟩ := split w t
  have a := intersect h p s
  have b := Submodule.finrank_sup_add_finrank_inf_eq H (P ⊔ Q)ᗮ
  have c := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have m := (P ⊔ Q).finrank_add_finrank_orthogonal
  have z := (H ⊔ (P ⊔ Q)ᗮ).finrank_le
  refine ⟨H,u,?_⟩
  apply le_trans _ (add_le_add_right ((le_div_iff₀ (sub_pos.mpr e)).mpr a) _)
  exact_mod_cast (show finrank ℝ H ≤ finrank ℝ P + finrank ℝ Q +
    finrank ℝ ↥(H ⊓ (P ⊔ Q)ᗮ) by omega)

theorem recorded (h : Compared v w Q ρ) (q : finrank ℝ Q ≤ r)
    (s : Spread v r ((finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g)))
    (p : 0 < g) (z : 0 ≤ θ) (f : Fixed L W (mat (raw v)) ε)
    (hard : Rigid L (fun i => op (W i)) r ζ)
    (x : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ ζ) (e : t < θ) :
    ∃ H : Submodule ℝ E, Floor w H t ∧
      (finrank ℝ H:ℝ) ≤ 2*r+2*ρ/(θ-t) := by
  obtain ⟨P,u,a⟩ := initial s p z f hard x
  obtain ⟨H,b,v⟩ := after h a e
  rw [two_mul (r:ℝ)]
  exact ⟨H,b,v.trans (add_le_add_left (by exact_mod_cast Nat.add_le_add u q) _)⟩


open ContinuousLinearMap

theorem inverse (f : Floor w H t) (T : E →L[ℝ] E)
    {a : ℝ} (p : 0 < t) (z : 0 ≤ a)
    (j : (∑ i, ‖T (w i)‖^2) ≤ t*a^2) :
    ‖T*Hᗮ.starProjection‖ ≤ a := by
  rw [← adjoint.norm_map,transpose_mul,proj_adj]
  refine opNorm_le_of_unit_norm z fun x u => ?_
  change ‖Hᗮ.starProjection (adjoint T x)‖ ≤ a
  apply le_of_sq_le_sq _ z
  apply le_of_mul_le_mul_left _ p
  refine (f (adjoint T x)).trans (le_trans (sum_le_sum ?_) j)
  intro i _
  rw [T.adjoint_inner_right,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (by rw [u,mul_one])

theorem turn (f : Floor w H t) (U V R : Rot E) {a : ℝ} (p : 0 < t) (z : 0 ≤ a)
    (j : (∑ i, ‖U (R (w i))-V (R (w i))‖^2) ≤ t*a^2) :
    ‖(op U-op V)*op R*Hᗮ.starProjection‖ ≤ a :=
  inverse f _ p z j
end Growth.SpectralFloor
end

/- Spectral meaning of one simultaneous sampling certificate, in
   operator form and with the deterministic output mask removed.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralSample
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join LinkRotation SamplingExpansion DirectSumList MixedCost LostVariance
open ShortRemainders ProperCuts RepeatedInput SpectralFloor
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 135000

variable {E D J I Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [Fintype J] [Fintype I] [DecidableEq I] [Fintype Ω]

def columns (b : OrthonormalBasis D ℝ E) (A : D → Ω → ℝ) (x : Ω) :=
  TwoFrames.coord b (fun i => A i x)

def read (b : OrthonormalBasis D ℝ E) (u : E) (i : D) := ⟪b i,u⟫

theorem iso (b : OrthonormalBasis D ℝ E) {k : ℕ} {u : Fin k → E}
    (o : Orthonormal ℝ u) : Iso (fun i j => read b (u j) i) := by
  apply from_dot
  intro i j
  have e := b.sum_inner_mul_inner (u i) (u j)
  refine (sum_congr rfl ?_).trans (e.trans (orthonormal_iff_ite.mp o i j))
  intro a _
  rw [real_inner_comm (b a) (u i)]
  rfl

theorem total (b : OrthonormalBasis D ℝ E) (A : D → Ω → ℝ) :
    (∑ x, ‖columns b A x‖^2) = mass A := by
  simp_rw [columns,Coordinates.dot]
  rw [mass,sum_comm]

theorem matrix (b : OrthonormalBasis D ℝ E) (A : D → (I → J) → ℝ) (v : E) :
    quadratic (read b v) (base A) = form (columns b A) v := by
  simp only [quadratic,Nuclear.pairing,base,mul_sum,SpectralFloor.form]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [columns,TwoFrames.pairing,sq,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold read;ring

theorem energy (b : OrthonormalBasis D ℝ E) (A : D → (I → J) → ℝ) :
    (∑ x, ‖columns b A x‖^2) = DirectSumList.energy A := by
  rw [total]
  simp only [DirectSumList.energy,base,mass,sq]

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {b : OrthonormalBasis D ℝ E}
  {q : D → ℝ} {u : E}

theorem row (h : TwoFrames.Mask b q Q) (w : u ∈ Qᗮ) (i : D) :
    q i * read b u i = read b u i := by
  rw [read,← TwoFrames.retained h,starProjection_eq_self_iff.mpr w]

theorem same (h : TwoFrames.Mask b q Q) (w : u ∈ Qᗮ) (A : D → Ω → ℝ) :
    form (columns b (fun i x => q i*A i x)) u = form (columns b A) u := by
  refine sum_congr rfl fun x _ => ?_
  rw [columns,columns,TwoFrames.pairing,TwoFrames.pairing]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change q i*A i x*read b u i = A i x*read b u i
  rw [mul_comm (q i),mul_assoc,row h w]


variable {M : Type} [Fintype M] [DecidableEq D]
  {T : (Option I → D) → ℝ} {ρ τ μ : ℝ}

def Simple (q : D → ℝ) (z : I → Table M D) (A : D → (I → D) → ℝ) :=
  DirectSumList.action A (fun i => DirectSumList.list q (z i))

def Extra (q : D → ℝ) (z : I → Table M D) (μ : ℝ) (A : D → (I → D) → ℝ) :=
  DirectSumList.action A (fun i => DirectSumList.extend q μ (z i))

def Choice (M : Type) [Fintype M] (b : OrthonormalBasis D ℝ E)
    (T : (Option I → D) → ℝ) (q : D → ℝ) (Q : Submodule ℝ E) (μ ρ τ : ℝ) :=
  ∃ z : I → Table M D,
    (∑ x, ‖columns b (Extra q z μ (view T)) x‖^2) ≤ 2*τ ∧
    Compared (columns b (view T)) (columns b (Simple q z (view T))) Q ρ

omit [FiniteDimensional ℝ E] in
theorem commute (q : D → ℝ) (z : I → Table M D) (T : (Option I → D) → ℝ) :
    Simple q z (view (BeforeMask.output q T)) =
      fun i j => q i*Simple q z (view T) i j := by
  funext i j
  rw [Simple,Simple,DirectSumList.action,DirectSumList.action,mul_sum]
  apply sum_congr rfl
  intro x _
  change _ * (q i*view T i x) = _
  rw [mul_left_comm]

theorem masked (h : TwoFrames.Mask b q Q)
    (w : Covered M (BeforeMask.output q T) T q μ ρ τ) :
    Choice M b T q Q μ ρ τ := by
  obtain ⟨z,u,v⟩ := w
  refine ⟨z,by rw [energy]; exact u,?_⟩
  intro k f a t o e l r
  refine v k _ a t (iso b o) ?_ ?_
  · intro j
    rw [matrix]
    exact (l j).trans_eq (same h (e j) (view T)).symm
  intro j
  change quadratic (read b (f j)) (base (Simple q z (view (BeforeMask.output q T)))) ≤ t
  rw [matrix,commute,same h (e j)]
  exact r j

omit [FiniteDimensional ℝ E] in
theorem unmasked (b : OrthonormalBasis D ℝ E)
    (w : Good M T q μ ρ τ) : Choice M b T q ⊥ μ ρ τ := by
  obtain ⟨z,u,v⟩ := w
  refine ⟨z,by rw [energy]; exact u,?_⟩
  intro k f a t o _ l r
  refine v k _ a t (iso b o) ?_ ?_
  · intro j
    rw [matrix]
    exact l j
  intro j
  rw [DirectSumList.front,matrix]
  exact r j


open Coordinates SlotAction CutSlots

omit [DecidableEq D] in
theorem entries (b : OrthonormalBasis D ℝ E) (A : D → Ω → ℝ) :
    arr b b (mat (raw (columns b A))) = Join.gram A := by
  funext i j
  rw [arr,raw_at,inner_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_right,real_inner_comm (b j),columns,TwoFrames.component,TwoFrames.component,
    mul_comm]

omit [DecidableEq D] in
theorem movement (b : OrthonormalBasis D ℝ E) (U : Rot E) {δ : ℝ}
    (n : normSq T ≤ 1) (s : Shift (TwoFrames.matrix b U) T δ) :
    commError (mat (raw (columns b (view T)))) U ≤ 2*|δ| := by
  have y := SpectralList.isometry (TwoFrames.orthogonal b b U)
  have z := SlotSpectrum.box_iso I (TwoFrames.orthogonal b b U)
  refine Coordinates.error b b U (by positivity) ?_
  rw [entries,← contraction (TwoFrames.matrix b U) z (view T),mul_pow,sq_abs]
  have u := (CoarseFit.size T).le.trans n
  refine (SpectralMotion.delta_at_most (view T) _ u ((rotate_energy y z _).le.trans u)).trans ?_
  rw [show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_left (CoarseFit.move s) (by norm_num)


variable {L : Type} {s : Finset L} {W : L → Rot E} {r : ℕ}
  {t d ε δ g ζ θ : ℝ}

def Prepared (M : Type) [Fintype M] (b : OrthonormalBasis D ℝ E)
    (T : (Option I → D) → ℝ) (q : D → ℝ) (μ τ t d : ℝ) :=
  ∃ (z : I → Table M D) (H : Submodule ℝ E),
    (∑ x, ‖columns b (Extra q z μ (view T)) x‖^2) ≤ 2*τ ∧
    SpectralFloor.Floor (columns b (Simple q z (view T))) H t ∧ (finrank ℝ H:ℝ) ≤ d

theorem spectral (h : Choice M b T q Q μ ρ τ) (k : finrank ℝ Q ≤ r)
    (a : SpectralFloor.Spread (columns b (view T)) r
      ((finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g)))
    (p : 0 < g) (y : 0 ≤ θ) (f : Fixed s W (mat (raw (columns b (view T)))) ε)
    (hard : Rigid s (fun i => op (W i)) r ζ)
    (x : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ ζ) (e : t < θ) :
    Prepared M b T q μ τ t (2*r+2*ρ/(θ-t)) := by
  obtain ⟨z,c,o⟩ := h
  obtain ⟨H,v,u⟩ := recorded o k a p y f hard x e
  exact ⟨z,H,c,v,u⟩

theorem sample (h : Choice M b T q Q μ ρ τ) (k : finrank ℝ Q ≤ r)
    (a : SpectralFloor.Spread (columns b (view T)) r
      ((finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g)))
    (p : 0 < g) (y : 0 ≤ θ) (n : normSq T ≤ 1)
    (f : ∀ i ∈ s, Shift (TwoFrames.matrix b (W i)) T δ)
    (hard : Rigid s (fun i => op (W i)) r ζ)
    (x : (finrank ℝ E:ℝ)^2*(g⁻¹*(2*|δ|)) ≤ ζ) (e : t < θ) :
    Prepared M b T q μ τ t (2*r+2*ρ/(θ-t)) :=
  spectral h k a p y (fun i v => movement b (W i) n (f i v)) hard x e

theorem relative (h : Choice M b T q Q μ ρ τ) (k : finrank ℝ Q ≤ r)
    (a : SpectralFloor.Spread (columns b (view T)) r
      ((finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g)))
    (p : 0 < g) (y : 0 ≤ θ) (n : normSq T ≤ 1)
    (f : ∀ i ∈ s, Shift (TwoFrames.matrix b (W i)) T δ)
    (hard : Rigid (Letters.rel W s) (fun U => op U) r ζ)
    (x : (finrank ℝ E:ℝ)^2*(g⁻¹*(4*|δ|)) ≤ ζ) (e : t < θ) :
    Prepared M b T q μ τ t (2*r+2*ρ/(θ-t)) := by
  refine spectral h k a p y ?_ hard x e
  intro U z
  obtain ⟨i,b',rfl⟩ := mem_image.mp z
  obtain ⟨j,m⟩ := mem_product.mp b'
  refine (Letters.distance _ _ _).trans ?_
  have c := movement b (W i.1) n (f _ j)
  have d := movement b (W i.2) n (f _ m)
  linarith only [c,d]


omit [DecidableEq D] in
theorem space (P : Submodule ℝ E) (v : Ω → E)
    (o : ∀ x : E, SpectralFloor.form v x ≤ d * ‖x‖^2) :
    (∑ i, ‖P.starProjection (v i)‖^2) ≤ (finrank ℝ P:ℝ)*d := by
  let e := stdOrthonormalBasis ℝ P
  have y (i) : ‖P.starProjection (v i)‖^2 =
      ∑ j, ⟪v i,(e j:E)⟫^2 := by
    change ‖P.orthogonalProjectionOnto (v i)‖^2 = _
    rw [← Coordinates.parseval e]
    refine sum_congr rfl fun j _ => ?_
    change ⟪(e j:E),P.starProjection (v i)⟫^2 = _
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (e j).prop,
      real_inner_comm]
  simp_rw [y]
  rw [sum_comm]
  have w (j) (_ : j ∈ univ) : SpectralFloor.form v (e j : E) ≤ d := by
    have a : ‖(e j:E)‖ = 1 := e.orthonormal.norm_eq_one _
    simpa only [a,one_pow,mul_one] using o (e j:E)
  simpa [SpectralFloor.form] using sum_le_sum w

omit [DecidableEq D] in
theorem spread {v : Ω → E} (u : 0 ≤ d)
    (o : ∀ x : E, SpectralFloor.form v x ≤ d * ‖x‖^2)
    (n : t+(r:ℝ)*d < ∑ i, ‖v i‖^2) : SpectralFloor.Spread v r t := by
  intro P h
  have a := (space P v o).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) u)
  refine lt_of_add_lt_add_right (lt_of_le_of_lt (add_le_add_right a t) (lt_of_lt_of_eq n ?_))
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    have e : Pᗮ.starProjection (v i) + P.starProjection (v i) = v i := by
      rw [P.starProjection_orthogonal_val,sub_add_cancel]
    have j := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜:=ℝ) _ _ (show ⟪Pᗮ.starProjection (v i),P.starProjection (v i)⟫ = 0 from by
        rw [real_inner_comm];exact Pᗮ.starProjection_apply_mem _ _ (P.starProjection_apply_mem _))
    simpa only [e,sq] using j


open Doubling

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem first [Nonempty D] (h : Holds T (slots ∅) d) : Cut (view T) d := by
  have v : Split (slots (∅ : Finset I)) (CoarseFit.frame I D) := by
    constructor
    · rintro (_|i) z x y y'
      · rfl
      exact (notMem_empty _ z).elim
    rintro (_|i) z x y y'
    · exact (z trivial).elim
    rfl
  have e : view T = fun i j => T ((CoarseFit.frame I D) (i,j)) := by
    funext i j
    rfl
  rw [e]
  exact CutSlots.read (X:=T) (s:=slots (∅:Finset I)) (e:=CoarseFit.frame I D) (a:=d) v h

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem operator (b : OrthonormalBasis D ℝ E)
    {T : (Option I → D) → ℝ} (h : Cut (view T) d) (u : 0 ≤ d) (x : E) :
    SpectralFloor.form (columns b (view T)) x ≤ d * ‖x‖^2 := by
  rw [← Coordinates.parseval b]
  simp only [SpectralFloor.form,columns,TwoFrames.pairing]
  exact Join.reverse h u (read b x)

omit [DecidableEq D] in
theorem distributed [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : 0 ≤ d)
    (h : Holds T (slots ∅) d) (n : t+(r:ℝ)*d < normSq T) :
    SpectralFloor.Spread (columns b (view T)) r t :=
  spread u (operator b (first h) u) (by rwa [total,CoarseFit.size])

omit [DecidableEq D] in
theorem wide [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : 0 ≤ d)
    (h : Sizes T 1 d) (n : t+(r:ℝ)*d < normSq T) :
    SpectralFloor.Spread (columns b (view T)) r t :=
  distributed b u (h _ (by rw [counted];simp)) n
end Growth.SpectralSample
end

/- A squared Schur test for the padded rows. Both the original
   columns and their normalizing factor may be chosen freely.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PaddedRows
open Finset hiding diag
open Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 375000

variable {E D J I A B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] [Fintype B] {r : ℝ}

theorem weighted (t : B → ℝ) (y : B → E) :
    ‖∑ j, t j • y j‖^2 ≤ (∑ j, |t j|)*(∑ j, |t j| * ‖y j‖^2) := by
  have v := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt |t j|)
    (fun j => Real.sqrt |t j| * ‖y j‖)
  have h (j) : Real.sqrt |t j| * (Real.sqrt |t j| * ‖y j‖) = ‖t j • y j‖ := by
    rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _),norm_smul,Real.norm_eq_abs]
  have w (j) : (Real.sqrt |t j| * ‖y j‖)^2 = |t j| * ‖y j‖^2 := by
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
  simp only [h,w,Real.sq_sqrt (abs_nonneg _)] at v
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans v

theorem schur (k : A → B → ℝ) (y : B → E)
    (p : 0 ≤ r) (row : ∀ i, ∑ j, |k i j| ≤ r) (col : ∀ j, ∑ i, |k i j| ≤ r) :
    ∑ i, ‖∑ j, k i j • y j‖^2 ≤ r^2*∑ j, ‖y j‖^2 := by
  calc
    _ ≤ ∑ i, r*∑ j, |k i j| * ‖y j‖^2 := sum_le_sum fun i _ =>
      (weighted (k i) y).trans (mul_le_mul_of_nonneg_right (row i) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,sq,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ p
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

variable [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype J]
  [DecidableEq J] {μ δ ε : ℝ}

def pad (W : I → J → D → ℝ) (μ : ℝ) (i : I) (z : J ⊕ D) (a : D) :=
  Sum.elim (fun j => W i j a) (fun j => μ * diag j a) z

def change (W h : I → J → D → ℝ) (μ : ℝ) (i : I) (j : J) (a : D) :=
  W i j a + h i j a * μ

theorem lift (v : (I → D) → E) (W h : I → J → D → ℝ) (μ : ℝ) (y : I → J) :
    ∑ z, rowCoeff h y z • rowEval v (pad W μ) z = rowEval v (change W h μ) y := by
  simp only [rowCoeff,rowEval,mix,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => rowLift h i (y i) z * pad W μ i z (x i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp [rowLift,pad,change,diag,ite_mul,mul_ite]


theorem small (v : (I → D) → E) (W h : I → J → D → ℝ) (μ : ℝ)
    (step : ∀ i j x, |h i j x| ≤ δ)
    (d : Fintype.card D * δ ≤ ε) (m : Fintype.card J * δ ≤ ε)
    (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) :
    ∑ y, ‖rowEval v (change W h μ) y-rowEval v W y‖^2 ≤
      (2*Fintype.card I*ε)^2*∑ z, ‖rowEval v (pad W μ) z‖^2 := by
  let k := fun y z => rowCoeff h y z-rowCoeff 0 y z
  have c (y : I → J) : rowEval v (change W h μ) y-rowEval v W y =
      ∑ z, k y z • rowEval v (pad W μ) z := by
    have e : change W 0 μ = W := by funext i j x; simp [change]
    simp only [k,sub_smul,sum_sub_distrib,lift,e]
  simp_rw [c]
  exact schur k _ (by positivity) (kernel_row step d p fit) (kernel_column step m p fit)

theorem shifted (v : (I → D) → E) (W Y : I → J → D → ℝ) (s : 0 < μ)
    (step : ∀ i j x, |Y i j x-W i j x| ≤ δ * μ)
    (d : Fintype.card D * δ ≤ ε) (m : Fintype.card J * δ ≤ ε)
    (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2) :
    ∑ y, ‖rowEval v Y y-rowEval v W y‖^2 ≤
      (2*Fintype.card I*ε)^2*∑ z, ‖rowEval v (pad W μ) z‖^2 := by
  let h := fun i j x => (Y i j x-W i j x)/μ
  have a (i j x) : |h i j x| ≤ δ := by
    unfold h
    rw [abs_div,abs_of_pos s,div_le_iff₀ s]
    exact step i j x
  have e : change W h μ = Y := by
    funext i j x
    unfold change h
    rw [div_mul_cancel₀ _ s.ne',add_sub_cancel]
  have q := small v W h μ a d m p fit
  rwa [e] at q

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem eval (b : OrthonormalBasis A ℝ E) (v : A → (I → D) → ℝ)
    (W : I → J → D → ℝ) :
    SpectralSample.columns b (DirectSumList.action v W) =
      rowEval (SpectralSample.columns b v) W := by
  funext y
  simp only [SpectralSample.columns,TwoFrames.coord,DirectSumList.action,rowEval,mix,
    smul_sum,sum_smul,smul_smul]
  rw [sum_comm]


open LinkRotation SlotAction DirectSumList SpectralSample Join

def image (R : D → D → ℝ) (W : I → J → D → ℝ) (i : I) (j : J) := LinkRotation.act R (W i j)
def weights (W : I → J → D → ℝ) (y : I → J) (x : I → D) := ∏ i, W i (y i) (x i)

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem products (R : D → D → ℝ) (W : I → J → D → ℝ) (y : I → J) :
    weights (image R W) y = LinkRotation.act (box I R) (weights W y) := by
  funext x
  simp only [weights,image,LinkRotation.act,box,← prod_mul_distrib]
  exact Fintype.prod_sum fun i j => R (x i) j * W i (y i) j

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem rotate_rows {R : D → D → ℝ} (v : Dot R) (T : D → (I → D) → ℝ)
    (W : I → J → D → ℝ) (y : I → J) (d : D) :
    action (rotate R (box I R) T) (image R W) d y =
      LinkRotation.act R (fun i => action T W i y) d := by
  change (∑ x, weights (image R W) y x *
    LinkRotation.act (box I R) (LinkRotation.row R T d) x) = _
  rw [products,SlotSpectrum.box_iso I v]
  simp only [weights,LinkRotation.row,LinkRotation.act,action,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem rotate_col (b : OrthonormalBasis D ℝ E) (V : Rot E)
    (T : D → (I → D) → ℝ) (W : I → J → D → ℝ) (y : I → J) :
    SpectralSample.columns b (action (rotate (TwoFrames.matrix b V) (box I (TwoFrames.matrix b V)) T)
      (image (TwoFrames.matrix b V) W)) y = V (SpectralSample.columns b (action T W) y) := by
  have a (d : D) := (rotate_rows (TwoFrames.orthogonal b b V) T W y d).trans
    (TwoFrames.read b V (fun i => action T W i y) d)
  refine Eq.trans ?_ (TwoFrames.expand b (V (SpectralSample.columns b (action T W) y)))
  apply congrArg (TwoFrames.coord b)
  exact funext a


omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem error (b : OrthonormalBasis A ℝ E) (T U : A → (I → D) → ℝ)
    (W : I → J → D → ℝ) (y : I → J) :
    ‖SpectralSample.columns b (action T W) y-SpectralSample.columns b (action U W) y‖^2 ≤
      mass (CoarseFit.sub T U)*∑ x, weights W y x ^ 2 := by
  have e : SpectralSample.columns b (action T W) y-SpectralSample.columns b (action U W) y =
      TwoFrames.coord b (fun i => ∑ x, CoarseFit.sub T U i x * weights W y x) := by
    rw [SpectralSample.columns,SpectralSample.columns,TwoFrames.coord,TwoFrames.coord,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← sub_smul,action,action,← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun x _ => by unfold CoarseFit.sub weights; ring
  rw [e,Coordinates.dot]
  exact cut_all _ _

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem norm {R : D → D → ℝ} (v : Dot R) (W : I → J → D → ℝ)
    (u : ∀ i j a, |W i j a| ≤ 1) (y : I → J) :
    ∑ x, weights (image R W) y x ^ 2 ≤ (Fintype.card (I → D):ℝ) := by
  rw [products]
  simp only [sq]
  rw [SlotSpectrum.box_iso I v]
  have a (x : I → D) (_ : x ∈ univ) : weights W y x * weights W y x ≤ 1 := by
    rw [← sq,← sq_abs]
    have w : |weights W y x| ≤ 1 := by
      rw [weights,abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => u i _ _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) w 2
  simpa using sum_le_sum a


open RepeatedInput
omit [InnerProductSpace ℝ E] in
theorem add (a v w : E) : ‖a-w‖^2 ≤ 2*(‖v-a‖^2 + ‖v-w‖^2) := by
  rw [norm_sub_rev a w]
  have z := dist_triangle w v a
  simp only [dist_eq_norm] at z
  rw [norm_sub_rev w v] at z
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans (by nlinarith [sq_nonneg (‖v-w‖-‖v-a‖)])

def loss (I J D : Type) [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] (u ε τ : ℝ) :=
  2*((Fintype.card (I → J):ℝ)*(u^2 * Fintype.card (I → D)) + (2*Fintype.card I*ε)^2*(2*τ))

theorem total (b : OrthonormalBasis D ℝ E) (V : Rot E)
    {T : (Option I → D) → ℝ} {u τ : ℝ}
    (W : I → J → D → ℝ) (a : ∀ i j x, |W i j x| ≤ 1)
    (h : Shift (TwoFrames.matrix b V) T u) (s : 0 < μ)
    (step : ∀ i j x, |image (TwoFrames.matrix b V) W i j x-W i j x| ≤ δ * μ)
    (d : Fintype.card D * δ ≤ ε) (m : Fintype.card J * δ ≤ ε)
    (p : 0 ≤ ε) (fit : Fintype.card I * ε ≤ 1/2)
    (e : ∑ z, ‖columns b (action (view T) (pad W μ)) z‖^2 ≤ 2*τ) :
    ∑ y, ‖V (columns b (action (view T) W) y)-columns b (action (view T) W) y‖^2 ≤
      loss I J D u ε τ := by
  let R := TwoFrames.matrix b V
  let Y := image R W
  let C := columns b (action (view T) Y)
  let A := columns b (action (view T) W)
  have r (y : I → J) : ‖C y - V (A y)‖^2 ≤ u^2 * Fintype.card (I → D) := by
    unfold C A Y R
    rw [← rotate_col b V (view T) W y]
    exact (error b _ _ _ _).trans (mul_le_mul (CoarseFit.move h)
      (norm (TwoFrames.orthogonal b b V) W a y) (by positivity) (sq_nonneg _))
  have t : ∑ y, ‖C y-A y‖^2 ≤ (2*Fintype.card I*ε)^2*(2*τ) := by
    unfold C A
    simp only [eval] at e ⊢
    exact (shifted _ W Y s step d m p fit).trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  refine (Finset.sum_le_sum (s := univ)
    (fun y _ => add (V (A y)) (C y) (A y))).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have u' := Finset.sum_le_sum (s := univ) (fun y _ => r y)
  rw [sum_const,nsmul_eq_mul,card_univ] at u'
  exact mul_le_mul_of_nonneg_left (add_le_add u' t) (by norm_num)
end Growth.PaddedRows
end

/- A common exceptional subspace for all future choices of turn.
   The required average is exactly the short-law comparison used
   for the public scalar block. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortTurns
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 325000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {law : Law E} {ε δ ρ g ζ : ℝ} {L : Finset (Rot E)}

theorem choose (law : Law E) (f : Rot E → ℝ) (h : law.mean f ≤ ε) :
    ∃ i ∈ law.atoms, f i.2 ≤ ε := by
  have ne : law.atoms.Nonempty := by
    by_contra! n
    have v := law.total
    rw [n,sum_empty] at v
    norm_num at v
  obtain ⟨i,y,w⟩ := Finset.exists_min_image law.atoms (fun j => f j.2) ne
  refine ⟨i,y,le_trans ?_ h⟩
  calc
    _ = (∑ j ∈ law.atoms, law.mass j) * f i.2 := by rw [law.total,one_mul]
    _ ≤ _ := by
      rw [sum_mul,Law.mean]
      exact sum_le_sum fun j u => mul_le_mul_of_nonneg_left (w j u) (law.pos j u)

variable [FiniteDimensional ℝ E] {B H : Submodule ℝ E} {r : ℕ}

theorem pair (law : Law E) (B : Submodule ℝ E) (x : E) :
    ⟪x,law.mean (tilted B) x⟫ = law.mean (fun U => ‖tilted B U x‖^2) := by
  simp only [Law.mean,sum_apply,smul_apply,inner_sum,real_inner_smul_right,
    tilted_inner,smul_eq_mul]

theorem trace (law : Law E) (B : Submodule ℝ E) :
    ⟪vec (1:E →L[ℝ] E),vec (law.mean (tilted B))⟫ ≤ (finrank ℝ B:ℝ) := by
  have t := tilted_average law B 1
  simp only [mul_one] at t
  rw [t]
  exact law.mean_le (tilted_rank B)

theorem positive (law : Law E) (B : Submodule ℝ E) (x : E) :
    0 ≤ ⟪x,law.mean (tilted B) x⟫ := by
  rw [pair,Law.mean]
  exact sum_nonneg fun i h => mul_nonneg (law.pos i h) (sq_nonneg _)


def activation (law : Law E) (B H : Submodule ℝ E) :=
  ∀ x ∈ Hᗮ, ⟪x,law.mean (tilted B) x⟫ ≤ (1/4:ℝ)*‖x‖^2

theorem gap (f : Fixed L id (law.mean (tilted B)) δ) (p : 0 < g)
    (u : (finrank ℝ E:ℝ)*g ≤ 1/8) :
    ∃ H : Submodule ℝ E, finrank ℝ H ≤ 8*finrank ℝ B ∧ activation law B H ∧
      Fixed L id H.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*δ)) := by
  obtain ⟨b,a,d⟩ := exists_diagonal (tilted_symmetric law B)
  have v (i) : ⟪b i,law.mean (tilted B) (b i)⟫ = a i := by
    rw [d.eval,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  have n (i) : 0 ≤ a i := (positive law B _).trans_eq (v i)
  have t := trace law B
  rw [pair_inner b,mat_vec,mat_vec] at t
  simp only [one_apply_eq_self,v] at t
  obtain ⟨x,y,m,h⟩ := empty_bin (fun i => a i-1/8) p
  rw [Fintype.card_fin] at m
  let s := univ.filter fun i => x < a i-1/8
  have lo (i) (h : i ∉ s) : a i-1/8 ≤ x :=
    le_of_not_gt fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hi (i) (z : i ∈ s) : x+g ≤ a i-1/8 :=
    (h i).resolve_left (not_le.mpr (mem_filter.mp z).2)
  have sep : Separated s a g := by
    intro i c j e
    exact (by linarith [hi i c,lo j e] : g ≤ a i-a j).trans (le_abs_self _)
  refine ⟨axis b s,?_,?_,?_⟩
  · have z : (s.card:ℝ)*(1/8) ≤ finrank ℝ B := by
      calc
        _ = ∑ _i ∈ s, (1/8:ℝ) := by simp
        _ ≤ ∑ i ∈ s, a i := sum_le_sum fun i e => by linarith only [p,y,hi i e]
        _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => n i)).trans t
    rw [axis_rank]
    exact_mod_cast (show (s.card:ℝ) ≤ 8*finrank ℝ B by linarith only [z])
  · intro z j
    rw [real_inner_comm,SpectralFloor.eval d,← Coordinates.parseval b,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases a : i ∈ s
    · simp [SpectralFloor.gone j a]
    exact mul_le_mul_of_nonneg_right (by linarith only [u,m,lo i a]) (sq_nonneg _)
  intro i j
  have e := d.cut (X:=op i) sep p (f i j)
  rwa [Fintype.card_fin] at e


def reduce (B H : Submodule ℝ E) (R : Rot E) (Z : E →L[ℝ] E) :=
  tilted B R * (Hᗮ.starProjection * Z)

theorem contraction (B H : Submodule ℝ E) (R : Rot E) (Z : E →L[ℝ] E) :
    ‖reduce B H R Z‖ ≤ ‖Z‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (tilted_bound B R)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) Hᗮ.starProjection_norm_le)

theorem retention (u : activation law B H) (Z : E →L[ℝ] E) :
    ∃ i ∈ law.atoms, 4 * ‖vec (reduce B H i.2 Z)‖^2 ≤ ‖vec Z‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  have e : law.mean (fun R => ‖vec (reduce B H R Z)‖^2) ≤ (1/4:ℝ) * ‖vec Z‖^2 := by
    unfold reduce
    rw [← tilted_average,pair_inner b,mat_vec,mat_vec,vec_norm b,mul_sum]
    refine sum_le_sum fun j _ => ?_
    refine (u _ (Hᗮ.starProjection_apply_mem (Z (b j)))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Hᗮ.norm_starProjection_apply_le _) 2) (by norm_num)
  obtain ⟨i,h,f⟩ := choose law _ e
  exact ⟨i,h,by linarith only [f]⟩

def fee (ρ ε : ℝ) := 2*ε+(1+ε)*(2*ρ)+2*ε

theorem obtain_turns (B : Submodule ℝ E) (x : law.Compares L ρ ε ε)
    (p : 0 ≤ ρ) (z : 0 ≤ ε) (h : 0 < g) (u : (finrank ℝ E:ℝ)*g ≤ 1/8)
    (v : 16*finrank ℝ B ≤ finrank ℝ E)
    (hard : Rigid L (fun R => op R) r ζ)
    (y : (finrank ℝ E:ℝ)^2*(g⁻¹ * fee ρ ε) ≤ ζ) :
    ∃ H : Submodule ℝ E, finrank ℝ H ≤ r ∧
      Fixed L id H.starProjection ζ ∧ activation law B H := by
  obtain ⟨H,i,a,l⟩ := gap (tilted_fix B x p z) h u
  have j : Fixed L id H.starProjection ζ := fun i c => (l _ c).trans y
  exact ⟨H,RankStage.small hard le_rfl (by omega) j,j,a⟩


variable {s : Finset (Rot E)} {k j : ℕ} {Z A : E →L[ℝ] E} {R : Rot E}

def Cells (law : Law E) (s : Finset (Rot E)) (B : Submodule ℝ E) (k : ℕ) (δ : ℝ) :=
  ∀ i ∈ law.atoms, ∀ t ⊆ s, ∃ u, RankStage.Cell t u k ∧
    ∀ U ∈ u, ∀ V ∈ u, ‖(op U-op V)*op i.2*Bᗮ.starProjection‖ ≤ δ

def Quiet (s : Finset (Rot E)) (H : Submodule ℝ E) (ε : ℝ) :=
  ∀ U ∈ s, ∀ V ∈ s, ‖(op U-op V)*H.starProjection‖ ≤ ε

theorem one_step (short : ‖Z‖ ≤ 1) (mask : ‖A*H.starProjection‖ ≤ ε)
    (near : ‖A*op R*Bᗮ.starProjection‖ ≤ δ) :
    ‖A*Z-A*reduce B H R Z‖ ≤ ε+δ := by
  have a : A-A*tilted B R = A*op R*Bᗮ.starProjection*op R⁻¹ := by
    rw [show Bᗮ.starProjection = 1-B.starProjection from B.starProjection_orthogonal,mul_sub,mul_one,sub_mul,mul_assoc A _ (op R⁻¹),
      ← map_mul,mul_inv_cancel,map_one,mul_one,tilted]
    simp only [mul_assoc]
  have b : A*Z-A*reduce B H R Z =
      A*H.starProjection*Z+(A-A*tilted B R)*(Hᗮ.starProjection*Z) := by
    rw [sub_mul A (A*tilted B R),mul_assoc A (tilted B R),reduce,
      ← mul_assoc A Hᗮ.starProjection,show Hᗮ.starProjection = 1-H.starProjection from H.starProjection_orthogonal,mul_sub,mul_one,
      sub_mul A (A*H.starProjection)]
    abel
  rw [b,a]
  apply le_trans (norm_add_le _ _)
  refine add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) short).trans mask)) ?_
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) short).trans
      Hᗮ.starProjection_norm_le)
  rwa [op_right]

theorem last (short : 4^j * ‖vec Z‖^2 ≤ (finrank ℝ E:ℝ))
    (p : 0 ≤ ρ) (z : (finrank ℝ E:ℝ) ≤ 4^j * ρ^2)
    (u : ‖A-A*Z‖ ≤ ε) (a : ‖A‖ ≤ 2) :
    ‖A‖ ≤ ε+2*ρ := by
  have f : ‖Z‖ ≤ ρ := by
    have v := (mat_op (vec Z))
    rw [mat_vec] at v
    exact v.trans (le_of_sq_le_sq (le_of_mul_le_mul_left (short.trans z) (by positivity)) p)
  calc
    _ = ‖(A-A*Z)+A*Z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add u
      ((norm_mul_le _ _).trans (mul_le_mul a f (norm_nonneg _) (by norm_num))))


theorem iterate (e : activation law B H) (c : Cells law s B k δ)
    (q : Quiet s H ε) (j : ℕ) :
    ∃ (t : Finset (Rot E)) (Z : E →L[ℝ] E),
      RankStage.Cell s t (k^j) ∧ ‖Z‖ ≤ 1 ∧ 4^j*‖vec Z‖^2 ≤ (finrank ℝ E:ℝ) ∧
      ∀ U ∈ t, ∀ V ∈ t,
        ‖(op U-op V)-(op U-op V)*Z‖ ≤ (j:ℝ)*(ε+δ) := by
  induction j with
  | zero =>
    have u : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa using norm_op (1:Rot E)
    refine ⟨s,1,RankStage.self s (by simp),u,?_,by simp⟩
    rw [pow_zero,one_mul]
    exact (vec_bound _).trans (mul_le_of_le_one_right (by positivity)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) u 2))
  | succ j ih =>
    obtain ⟨t,Z,h,u,f,v⟩ := ih
    obtain ⟨i,h',m⟩ := retention e Z
    obtain ⟨r,l,x⟩ := c i h' t h.1
    refine ⟨r,reduce B H i.2 Z,RankStage.next h l,(contraction _ _ _ _).trans u,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left m (by positivity)).trans f
    intro U a V b
    have step := one_step u (q _ (h.1 (l.1 a)) _ (h.1 (l.1 b))) (x U a V b)
    have y := v _ (l.1 a) _ (l.1 b)
    rw [Nat.cast_succ,add_mul,one_mul]
    have z := (norm_add_le _ _).trans (add_le_add y step)
    rwa [sub_add_sub_cancel] at z

theorem count (e : activation law B H) (c : Cells law s B k δ)
    (q : Quiet s H ε) (p : 0 ≤ ρ) (z : (finrank ℝ E:ℝ) ≤ 4^j * ρ^2)
    (far : ∀ U ∈ s, ∀ V ∈ s, U ≠ V → (j:ℝ)*(ε+δ)+2*ρ < ‖op U-op V‖) :
    s.card ≤ k^j := by
  obtain ⟨t,Z,w,_,h,v⟩ := iterate e c q j
  have s₁ : t.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro U a V b
    by_contra n
    refine (far _ (w.1 a) _ (w.1 b) n).not_ge (last h p z (v _ a _ b) ?_)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  exact w.2.trans (by simpa using Nat.mul_le_mul_left (k^j) s₁)


theorem compare (B : Submodule ℝ E) {u v : ℝ} (x : law.Compares L ρ ε ε)
    (p : 0 ≤ ρ) (z : 0 ≤ ε) (h : 0 < g) (m : (finrank ℝ E:ℝ)*g ≤ 1/8)
    (b : 16*finrank ℝ B ≤ finrank ℝ E)
    (hard : Rigid L (fun R => op R) r ζ)
    (y : (finrank ℝ E:ℝ)^2*(g⁻¹ * fee ρ ε) ≤ ζ)
    (q : ∀ H : Submodule ℝ E, finrank ℝ H ≤ r → Fixed L id H.starProjection ζ → Quiet s H u)
    (c : Cells law s B k δ) (o : 0 ≤ v) (d : (finrank ℝ E:ℝ) ≤ 4^j * v^2)
    (far : ∀ U ∈ s, ∀ V ∈ s, U ≠ V → (j:ℝ)*(u+δ)+2*v < ‖op U-op V‖) :
    s.card ≤ k^j := by
  obtain ⟨H,w,a,t⟩ := obtain_turns B x p z h m b hard y
  exact count t c (q _ w a) o d far
end Growth.ShortTurns
end

/- Count only the random rows of a masked sample. Its other
   summands run through an already controlled space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RecordedRows
open Finset hiding diag
open Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open DirectSumList ShortTurns SpectralSample RepeatedInput SlotAction
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 260000

variable {E D I M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [Fintype I] {n : ℕ} {b : OrthonormalBasis D ℝ E}

theorem entry (b : OrthonormalBasis D ℝ E) (y : E) (j : D) :
    |⟪b j,y⟫| ≤ ‖y‖ := by
  simpa only [b.orthonormal.norm_eq_one,one_mul] using abs_real_inner_le_norm (b j) y

theorem norm (b : OrthonormalBasis D ℝ E) (x : D → ℝ)
    (u : ∀ j, |x j| ≤ 1) : ‖TwoFrames.coord b x‖ ≤ Fintype.card D := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s:=univ) (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro i _
  rw [norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]
  exact u i

def count (I D : Type) [Fintype I] [Fintype D] (n : ℕ) :=
  (2*n+1)^(Fintype.card I*Fintype.card D)

theorem record [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (x : I → E) (p : 0 < n) (u : ∀ i, ‖x i‖ ≤ Fintype.card D) (R : Rot E) (l : Finset (Rot E)) :
    ∃ s, RankStage.Cell l s (count I D n) ∧
      ∀ U ∈ s, ∀ V ∈ s, ∀ i, ‖U (R (x i))-V (R (x i))‖ ≤
        (Fintype.card D:ℝ)^2 / n := by
  let d := (Fintype.card D:ℝ)
  let w := fun (U : Rot E) i k => ⟪b k,U (R (x i))⟫ / d
  have t : 0 < d := by unfold d; positivity
  have h (U : Rot E) (_ : U ∈ l) (i k) : |w U i k| ≤ 1 := by
    rw [show w U i k = _ / d from rfl,abs_div,abs_of_pos t,div_le_iff₀ t,one_mul]
    exact (entry b _ _).trans (by simpa only [U.norm_map,R.norm_map] using u i)
  obtain ⟨s,v,m,a⟩ := RecordList.record l w p h
  refine ⟨s,⟨v,m⟩,?_⟩
  intro U g V j i
  have y (k) : |⟪b k,U (R (x i))-V (R (x i))⟫| ≤ 1/(n:ℝ)*d := by
    have f := a U g V j i k
    unfold w at f
    rw [← sub_div,abs_div,abs_of_pos t,div_le_iff₀ t] at f
    rwa [inner_sub_right]
  exact (onb_bound b _ y).trans_eq (by unfold d;ring)

variable [Fintype M] [DecidableEq D] {q : D → ℝ}

omit [Fintype D] in
theorem unit (v : Block q) (u : Table M D) (j : M ⊕ D) (a : D) :
    |DirectSumList.list q u j a| ≤ 1 := by
  cases j with
  | inl m =>
    have k : (1:ℝ) ≤ Real.sqrt (Fintype.card M) := by
      have : Nonempty M := ⟨m⟩
      exact Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
    rw [DirectSumList.list,Sum.elim_inl,NoiseFrame.row,Sum.elim_inl,
      abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    have s : |signAt u (m,a)| = 1 := by unfold signAt; split <;> simp
    rw [s]
    rcases v a with t|t
    · simp [t]
    · simpa only [t,abs_one,one_mul] using div_le_one_of_le₀ k (by positivity)
  | inr i =>
    rcases v a with t|t <;> simp [DirectSumList.list,t,diag]; split <;> simp


def delta (U V R : Rot E) := (V * R)⁻¹ * (U * R)

theorem dist (U V R : Rot E) (x : E) :
    ‖delta U V R x - x‖ = ‖U (R x)-V (R x)‖ := by
  rw [← (V * R).norm_map (delta U V R x - x), map_sub]
  have e : (V * R) * delta U V R = U * R := by rw [delta,mul_inv_cancel_left]
  exact congrArg (fun g : Rot E => ‖g x - (V * R) x‖) e

theorem difference (b : OrthonormalBasis D ℝ E) (U V R : Rot E)
    (x : D → ℝ) (a : D) :
    |LinkRotation.act (TwoFrames.matrix b (delta U V R)) x a-x a| ≤
      ‖U (R (TwoFrames.coord b x))-V (R (TwoFrames.coord b x))‖ := by
  have o : ⟪b a,TwoFrames.coord b x⟫ = x a := by
    rw [real_inner_comm,TwoFrames.pairing]
    simp [orthonormal_iff_ite.mp b.orthonormal]
  have e := entry b (delta U V R (TwoFrames.coord b x)-TwoFrames.coord b x) a
  rw [dist,inner_sub_right,o] at e
  rwa [TwoFrames.read]

variable [FiniteDimensional ℝ E] {U V R : Rot E} {Q : Submodule ℝ E} {η γ : ℝ}

theorem control (t : ‖(op U-op V)*Q.starProjection‖ ≤ η)
    (h : commError Q.starProjection R ≤ γ) :
    ‖(op U-op V)*op R*Q.starProjection‖ ≤ η+2*γ := by
  let A := op U-op V
  let P := Q.starProjection
  have m : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have u : A*op R*P = A*P*op R-A*(P*op R-op R*P) := by
    rw [mul_sub,← mul_assoc,sub_sub_cancel,mul_assoc]
  rw [show (op U-op V)*op R*Q.starProjection = _ from u]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_mul t (norm_op _) (norm_nonneg _)
      ((norm_nonneg _).trans t)).trans_eq (mul_one _))
  · exact (norm_mul_le _ _).trans (mul_le_mul m h (norm_nonneg _) (by norm_num))

theorem deterministic (v : TwoFrames.Mask b q Q) (u : Table M D) (j : D) :
    TwoFrames.coord b (DirectSumList.list q u (Sum.inr j)) = Q.starProjection (b j) := by
  have e := v.2 j
  rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,
    sub_apply,one_apply_eq_self] at e
  have w : Q.starProjection (b j) = b j-q j • b j := by rw [← e,sub_sub_cancel]
  rw [w]
  simp [DirectSumList.list,TwoFrames.coord,diag,mul_ite,sub_smul]


variable [Nonempty D] {μ δ : ℝ} {s : Finset (Rot E)}

theorem select (v : TwoFrames.Mask b q Q) (z : I → Table M D)
    (p : 0 < n) (t : Quiet s Q η) (h : commError Q.starProjection R ≤ γ)
    (l : Finset (Rot E)) (r : l ⊆ s)
    (u : (Fintype.card D:ℝ)^2 / n ≤ δ*μ) (y : η+2*γ ≤ δ*μ) :
    ∃ w, RankStage.Cell l w (count (I × M) D n) ∧
      ∀ U ∈ w, ∀ V ∈ w, ∀ i j a,
      |PaddedRows.image (TwoFrames.matrix b (delta U V R))
        (fun i => DirectSumList.list q (z i)) i j a-DirectSumList.list q (z i) j a| ≤ δ*μ := by
  let L := fun i => DirectSumList.list q (z i)
  let x := fun (i : I × M) => TwoFrames.coord b (L i.1 (Sum.inl i.2))
  have e (i : I × M) : ‖x i‖ ≤ Fintype.card D := norm b _ (unit v.1 _ _)
  obtain ⟨w,k,f⟩ := record b x p e R l
  refine ⟨w,k,?_⟩
  intro U c V d i j a
  refine (difference b U V R (L i j) a).trans ?_
  cases j with
  | inl m => exact (f U c V d (i,m)).trans u
  | inr j =>
    unfold L
    rw [deterministic v]
    have o := control (t U (r (k.1 c)) V (r (k.1 d))) h
    have g := ((op U-op V)*op R*Q.starProjection).le_opNorm (b j)
    rw [b.orthonormal.norm_eq_one,mul_one] at g
    exact g.trans (o.trans y)


variable [DecidableEq I] {T : (Option I → D) → ℝ}
  {law : Law E} {u τ ε t a c : ℝ}

structure Budget (I M D : Type) [Fintype I] [Fintype M] [Fintype D]
    [DecidableEq I] (n : ℕ) (η γ μ δ ε u τ t a : ℝ) : Prop where
  steps : 0 < n
  gain : 0 < μ
  net : (Fintype.card D:ℝ)^2 / n ≤ δ*μ
  old : η+2*γ ≤ δ*μ
  input : Fintype.card D * δ ≤ ε
  output : Fintype.card (M ⊕ D) * δ ≤ ε
  pos : 0 ≤ ε
  fit : Fintype.card I * ε ≤ 1/2
  low : 0 < t
  err : 0 ≤ a
  inverse : PaddedRows.loss I (M ⊕ D) D u ε τ ≤ t*a^2

theorem cells (v : TwoFrames.Mask b q Q) (h : Prepared M b T q μ τ t c)
    (cost : Budget I M D n η γ μ δ ε u τ t a)
    (z : Quiet s Q η) (w : ∀ i ∈ law.atoms, commError Q.starProjection i.2 ≤ γ)
    (o : ∀ i ∈ law.atoms, ∀ U ∈ s, ∀ V ∈ s,
      Shift (TwoFrames.matrix b (delta U V i.2)) T u) :
    ∃ B : Submodule ℝ E, (finrank ℝ B:ℝ) ≤ c ∧
      Cells law s B (count (I × M) D n) a := by
  obtain ⟨f,B,p,g,r⟩ := h
  refine ⟨B,r,?_⟩
  intro i y l j
  obtain ⟨w,k,e⟩ := select v f cost.steps z (w i y) l j cost.net cost.old
  refine ⟨w,k,?_⟩
  intro U m V h
  refine SpectralFloor.turn g U V i.2 cost.low cost.err ?_
  let W := fun i => DirectSumList.list q (f i)
  have bnd : ∀ i j x, |W i j x| ≤ 1 := fun i j => unit v.1 (f i) j
  have d := PaddedRows.total b (delta U V i.2) W bnd
    (o i y U (j (k.1 m)) V (j (k.1 h))) cost.gain (e U m V h)
    cost.input cost.output cost.pos cost.fit (τ:=τ) p
  simp only [dist] at d
  exact d.trans cost.inverse
end Growth.RecordedRows
end

/- Passage to an arbitrary short word of the law. The estimates
   for the tensor and its deterministic projection use the same word.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SampleWords
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation SlotAction FreezeList TwoFrames RecordedRows ShortTurns
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 180000

variable {E D Ω A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [Fintype Ω] [Fintype A] {a c : ℝ}

theorem triangle {x y z : A → ℝ} (p : 0 ≤ a) (r : 0 ≤ c)
    (h : distance x y ≤ a^2) (u : distance y z ≤ c^2) :
    distance x z ≤ (a+c)^2 := by
  let t := ∑ i, (x i-y i)*(y i-z i)
  have k : t^2 ≤ a^2*c^2 := (Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => x i-y i) (fun i => y i-z i)).trans
    (mul_le_mul h u (by positivity) (sq_nonneg _))
  have s : t ≤ a*c := le_of_sq_le_sq (k.trans_eq (mul_pow a c 2).symm) (by positivity)
  have e : distance x z = distance x y+2*t+distance y z := by
    unfold distance t
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  linarith

variable {b : OrthonormalBasis D ℝ E} {U V : Rot E} {X : (Ω → D) → ℝ}

def run (b : OrthonormalBasis D ℝ E) (U : Rot E) (x : (Ω → D) → ℝ) :=
  LinkRotation.act (box Ω (TwoFrames.matrix b U)) x

theorem product (b : OrthonormalBasis D ℝ E) (U V : Rot E) (x : (Ω → D) → ℝ) :
    run b (U * V) x = run b U (run b V x) :=
  (CellAction.action (CellAction.layers Ω (TwoFrames.product b b b U V)) x).symm

theorem conserve (b : OrthonormalBasis D ℝ E) (U : Rot E) (x y : (Ω → D) → ℝ) :
    distance (run b U x) (run b U y) = distance x y :=
  FreezeList.conserve (SlotAction.orth Ω (TwoFrames.orthogonal b b U)) _ _

theorem identical (b : OrthonormalBasis D ℝ E) (x : (Ω → D) → ℝ) :
    run b 1 x = x := by
  funext i
  have e (y : Ω → D) :
      box Ω (TwoFrames.matrix b 1) i y = if y = i then 1 else 0 := by
    simp only [box,TwoFrames.matrix,mixed,show ∀ x : E, (1 : Rot E) x = x from fun _ => rfl,
      orthonormal_iff_ite.mp b.orthonormal]
    rw [prod_boole]
    simp [funext_iff,eq_comm]
  simp [run,LinkRotation.act,e]

theorem mul (p : 0 ≤ a) (r : 0 ≤ c)
    (h : Shift (matrix b U) X a) (w : Shift (matrix b V) X c) :
    Shift (matrix b (U*V)) X (a+c) := by
  change distance X (run b (U*V) X) ≤ _
  rw [product]
  exact triangle p r (y:=run b U X) h ((conserve b U _ _).le.trans w)

theorem inv (h : Shift (matrix b U) X a) : Shift (matrix b U⁻¹) X a := by
  change distance X (run b U⁻¹ X) ≤ _
  rw [← conserve b U,← product,mul_inv_cancel,identical]
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => sub_sq_comm _ _)) h


variable {L : Finset (Rot E)} {q p : ℕ}

theorem word (hp : 0 ≤ a) (h : ∀ R ∈ L, Shift (matrix b R) X a)
    (v : U ∈ L^q) : Shift (matrix b U) X (q*a) := by
  induction q generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    subst U
    change distance X (run b 1 X) ≤ _
    simp [identical,distance]
  | succ q ih =>
    rw [pow_succ] at v
    obtain ⟨R,l,S,r,rfl⟩ := mem_mul.mp v
    rw [Nat.cast_succ,add_mul,one_mul]
    exact mul (by positivity) hp (ih l) (h S r)

theorem group (W : E →L[ℝ] E) (U V : Rot E) :
    commError W (U*V) ≤ commError W U + commError W V := by
  have z : W * op (U*V)- op (U*V)*W =
      (W*op U-op U*W)*op V + op U*(W*op V-op V*W) := by
    rw [map_mul,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel
  unfold commError
  rw [z]
  exact (norm_add_le _ _).trans_eq (by rw [op_left,op_right])

theorem comm {W : E →L[ℝ] E} (h : Fixed L id W a) (v : U ∈ L^q) :
    commError W U ≤ q*a := by
  induction q generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    simp [v,commError]
  | succ q ih =>
    rw [pow_succ] at v
    obtain ⟨R,l,S,r,rfl⟩ := mem_mul.mp v
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (group W R S).trans (add_le_add (ih l) (h S r))


variable {law : Law E} {s : Finset (Rot E)} {η γ u : ℝ}

theorem law_shift (hp : 0 ≤ a) (h : ∀ R ∈ L, Shift (matrix b R) X a)
    (v : s ⊆ L^p) (w : law.Short L q) (m : 2*(p+q:ℝ)*a ≤ u) :
    ∀ i ∈ law.atoms, ∀ U ∈ s, ∀ V ∈ s, Shift (matrix b (delta U V i.2)) X u := by
  intro i j U k V l
  obtain ⟨r,t⟩ := mem_marks.mp (w j)
  have d : Shift (matrix b i.2) X (q*a) := (word hp h t).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast r) hp) 2)
  have f (W) (g : W ∈ s) := mul (by positivity) (by positivity) (word hp h (v g)) d
  exact (mul (by positivity) (by positivity) (inv (f V l)) (f U k)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)

theorem law_comm {W : E →L[ℝ] E} (hp : 0 ≤ a) (h : Fixed L id W a)
    (w : law.Short L q) (m : q*a ≤ γ) :
    ∀ i ∈ law.atoms, commError W i.2 ≤ γ := by
  intro i j
  obtain ⟨r,t⟩ := mem_marks.mp (w j)
  exact (comm h t).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast r) hp).trans m)


variable [FiniteDimensional ℝ E]
  {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
  [DecidableEq D] [Nonempty D] {r j n : ℕ} {μ τ ζ δ ε t y ξ : ℝ}
  {T : (Option I → D) → ℝ} {mask : D → ℝ} {Q : Submodule ℝ E}

structure Supply (L : Finset (Rot E)) (law : Law E) (s : Finset (Rot E))
    (r p q j : ℕ) (ζ η y : ℝ) : Prop where
  words : s ⊆ L^p
  short : law.Short L q
  matchLaw : ∃ ρ ω g : ℝ, law.Compares L ρ ω ω ∧ 0 ≤ ρ ∧ 0 ≤ ω ∧
    0 < g ∧ (finrank ℝ E:ℝ)*g ≤ 1/8 ∧
    (finrank ℝ E:ℝ)^2*(g⁻¹ * ShortTurns.fee ρ ω) ≤ ζ
  rigid : Rigid L (fun R => op R) r ζ
  quiet : ∀ H : Submodule ℝ E, finrank ℝ H ≤ r → Fixed L id H.starProjection ζ → Quiet s H η
  separate : ∃ v : ℝ, 0 ≤ v ∧ (finrank ℝ E:ℝ) ≤ 4^j * v^2 ∧
    ∀ U ∈ s, ∀ V ∈ s, U ≠ V → (j:ℝ)*(η+y)+2*v < ‖op U-op V‖

theorem reject (w : Supply L law s r p q j ζ η y)
    (cost : Budget I M D n η γ μ δ ε u τ t y)
    (size : RecordedRows.count (I × M) D n ^ j < s.card)
    (dim : 16*c ≤ (finrank ℝ E:ℝ))
    (v : Mask b mask Q) (k : finrank ℝ Q ≤ r)
    (f : Fixed L id Q.starProjection ξ) (g : 0 ≤ ξ) (e : ξ ≤ ζ)
    (h : ∀ R ∈ L, Shift (matrix b R) T a) (l : 0 ≤ a)
    (ex : q*ξ ≤ γ) (ey : 2*(p+q:ℝ)*a ≤ u) :
    ¬ SpectralSample.Prepared M b T mask μ τ t c := by
  intro d
  have z := w.quiet Q k (fun i t => (f i t).trans e)
  obtain ⟨B,x,o⟩ := cells v d cost z (law_comm g f w.short ex)
    (law_shift l h w.words w.short ey)
  have bound : 16 * finrank ℝ B ≤ finrank ℝ E := by
    exact_mod_cast (mul_le_mul_of_nonneg_left x (show (0:ℝ) ≤ 16 by norm_num)).trans dim
  obtain ⟨ρ,ω,_,m,m₁,m₂,m₃,m₄,m₅⟩ := w.matchLaw
  obtain ⟨_,z₁,z₂,z₃⟩ := w.separate
  exact size.not_ge (ShortTurns.compare B m m₁ m₂ m₃ m₄ bound w.rigid m₅ w.quiet o z₁ z₂ z₃)
end Growth.SampleWords
end

/- Recover the actual operator alphabet from an escaped sample.
   This also treats a sample made after changing the active mask.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SampleExit
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open SlotAction TwoFrames SpectralList ChangeFrame CellAction CutSlots DirectSumList
open SampleWords RepeatedInput
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 230000

variable {D E : Type} [Fintype D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V R S : D → D → ℝ}

theorem across (b : OrthonormalBasis D ℝ E) (v : Dot V) :
    Dot (swap V) := by
  obtain ⟨c,e⟩ := reframe (V:=swap V) b v
  have d : mixed c b 1 = swap V := by
    funext i j
    change ⟪c i,b j⟫ = _
    rw [e,real_inner_comm,component]
  rw [← d]
  exact orthogonal c b 1

theorem adapted (b : OrthonormalBasis D ℝ E) (v : Dot V) :
    ∃ c : OrthonormalBasis D ℝ E, mixed c b 1 = V := by
  obtain ⟨c,e⟩ := reframe b (across b v)
  refine ⟨c,?_⟩
  funext i j
  change ⟪c i,b j⟫ = _
  rw [e,real_inner_comm,component]

theorem extract {Z : D → D → ℝ} (v : Dot (swap V)) (u : Compose S V Z) (i j : D) :
    S i j = ∑ k, Z i k * V j k := by
  simp only [← u i, sum_mul,mul_assoc]
  rw [sum_comm]
  have h (a) : (∑ b, V a b*V j b) = if a=j then 1 else 0 := v a j
  simp [← mul_sum,h]

theorem transform (b c : OrthonormalBasis D ℝ E) (e : mixed c b 1 = V)
    (v : Dot V) (U : Rot E) (h : Conj V (matrix b U) S) : matrix c U = S := by
  obtain ⟨Z,q,w⟩ := h
  have d := TwoFrames.conjugate b c U
  rw [e] at d
  obtain ⟨Y,g,x⟩ := d
  have l : Z = Y := funext fun i => funext fun j => (q i j).symm.trans (g i j)
  subst Z
  exact funext fun i => funext fun j =>
    (extract (across b v) x i j).trans (extract (across b v) w i j).symm


open Doubling SpectralSample RecordedRows

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty D] [DecidableEq D]
  {r : ℕ} {L : Finset (Rot E)} {T : (Option I → D) → ℝ} {mask : D → ℝ}
  {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {ξ a κ ρ τ μ ζ : ℝ}

def Test (I M D : Type) [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
    (L : Finset (Rot E)) (r : ℕ) (ξ a κ ρ τ μ : ℝ) :=
  let d := (finrank ℝ E:ℝ)
  ∃ (law : Law E) (s : Finset (Rot E)) (p q j n : ℕ) (ζ η y γ δ ε u t g θ : ℝ),
    Supply L law s r p q j ζ η y ∧
    Budget I M D n η γ μ δ ε u τ t y ∧
    RecordedRows.count (I × M) D n ^ j < s.card ∧
    0 ≤ ξ ∧ ξ ≤ ζ ∧ 0 ≤ a ∧ q*ξ ≤ γ ∧ 2*(p+q:ℝ)*a ≤ u ∧
    0 < g ∧ t < θ ∧ d^2*(g⁻¹*(2*|a|)) ≤ ζ ∧
    0 ≤ κ ∧ d*(θ+d*g)+r*κ < 1 ∧ 16*(2*r+2*ρ/(θ-t)) ≤ d

theorem reject (test : Test I M D L r ξ a κ ρ τ μ)
    (v : Mask b mask Q) (k : finrank ℝ Q ≤ r)
    (f : Fixed L id Q.starProjection ξ)
    (h : ∀ U ∈ L, Shift (TwoFrames.matrix b U) T a)
    (z : normSq T = 1) (e : Sizes T 1 κ) :
    ¬ Choice M b T mask Q μ ρ τ := by
  obtain ⟨law,s,p,q,j,n,ζ,η,y,γ,δ,ε,u,t,g,θ,w,cost,size,h₁,h₂,h₃,ex,ey,hg,ht,
    bound,kk,wide₀,rank⟩ := test
  intro d
  apply SampleWords.reject w cost size rank v k f h₁ h₂ h h₃ ex ey
  have o : 0 ≤ θ := (cost.low.trans ht).le
  rw [← z] at wide₀
  exact sample (W:=id) d k (wide b kk e wide₀) hg o z.le h w.rigid bound ht

omit [Nonempty D] [DecidableEq D] in
theorem full (b : OrthonormalBasis D ℝ E) :
    Mask b (fun _ => 1) ⊥ := by
  refine ⟨fun _ => .inr rfl,fun i => ?_⟩
  simp [starProjection_eq_self_iff]

omit [FiniteDimensional ℝ E] in
theorem empty (L : Finset (Rot E)) (h : 0 ≤ ξ) :
    Fixed L id (⊥ : Submodule ℝ E).starProjection ξ := by
  intro i _
  simpa [commError] using h


variable {J : Type} {W : J → Rot E} {l : Finset J} {m : ℕ} {x δ f : ℝ}

def angle (s : Finset I) (D : Type) [Fintype D] (δ ζ f : ℝ) :=
  4*(Fintype.card D)*Real.sqrt (MovingMask.cost (Option s) D δ ζ/f)

omit [Fintype I] [DecidableEq I] in
theorem escape (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (room : ∀ t, ThresholdCell.Allow l t m x 2 →
      Test (Fin 5) M D (Letters.rel W t) r 0 (angle s D δ ζ f)
        ((Fintype.card D:ℝ)^3*(a/f)^4) ρ τ μ) :
    ¬ MovingChoice.Escape M s (Family b (Letters.pair W)) l m x δ ζ a f ρ τ μ := by
  rintro ⟨t,V,B,X,cell,v,n,cut,h,good⟩
  obtain ⟨c,e⟩ := adapted b v
  have y : ∀ U ∈ Letters.rel W t, Shift (TwoFrames.matrix c U) X (angle s D δ ζ f) := by
    intro U u
    obtain ⟨i,o,rfl⟩ := mem_image.mp u
    rw [transform b c e v (Letters.pair W i) (h i o).2.1]
    exact (h i o).2.2
  have z : Sizes X 1 ((Fintype.card D:ℝ)^3*(a/f)^4) := by
    intro p k
    exact cut p (by rw [k]; decide) (by rw [k]; simp)
  exact reject (room t cell) (full c) (by simp) (empty _ le_rfl) y n z
    (unmasked c (good _ (full c).1))

omit [FiniteDimensional ℝ E] [Nonempty D] [DecidableEq D] in
theorem lift {Ω : Type} [Fintype Ω] {Y : (Ω → D) → ℝ}
    (h : ∀ i ∈ l, Shift (Family b W i) Y δ) (p : 0 ≤ δ) :
    ∀ U ∈ Letters.rel W l, Shift (TwoFrames.matrix b U) Y (2*δ) := by
  intro U u
  obtain ⟨i,o,rfl⟩ := mem_image.mp u
  obtain ⟨i₁,i₂⟩ := mem_product.mp o
  rw [two_mul]
  exact SampleWords.mul p p (SampleWords.inv (h _ i₁)) (h _ i₂)


theorem original (test : Test I M D (Letters.rel W l) r ξ (2*δ) κ ρ τ μ)
    (v : Mask b mask Q) (k : finrank ℝ Q ≤ r)
    (f : Fixed (Letters.rel W l) id Q.starProjection ξ)
    (h : ∀ j ∈ l, Shift (Family b W j) T δ) (p : 0 ≤ δ)
    (z : normSq T = 1) (e : Sizes T 1 κ) :
    ¬ ShortRemainders.Covered M (BeforeMask.output mask T) T mask μ ρ τ :=
  fun d => reject test v k f (lift h p) z e (masked v d)
end Growth.SampleExit
end

/- One local exclusion with the numerical hypotheses explicit.
   Both the original sample and any resampled tensor are covered by
   one requirement on the relative alphabets. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SixExit
open Finset Module Submodule InnerProductSpace TwoFrames Letters
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open SampleExit RecordedRows BlockRun
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 350000

variable {I A M D E : Type} [Fintype M] [Fintype D] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem weaken {H : Type} [Fintype H] [DecidableEq H]
    {L : Finset (Rot E)} {r : ℕ} {ξ a κ ρ τ μ ξ' a' κ' : ℝ}
    (card : Fintype.card A = Fintype.card H)
    (h : Test H M D L r ξ a κ ρ τ μ)
    (z : 0 ≤ ξ') (u : ξ' ≤ ξ) (x : 0 ≤ a') (v : a' ≤ a) (p : 0 ≤ κ') (y : κ' ≤ κ) :
    Test A M D L r ξ' a' κ' ρ τ μ := by
  obtain ⟨law,s,P,q,j,n,ζ,η,w,γ,δ,ε,b,t,g,θ,S,cost,size,_,h₂,h₃,ex,ey,hg,ht,
    bound,_,wide,rank⟩ := h
  refine ⟨law,s,P,q,j,n,ζ,η,w,γ,δ,ε,b,t,g,θ,S,?_,?_,z,u.trans h₂,x,
    le_trans ?_ ex,le_trans ?_ ey,hg,ht,le_trans ?_ bound,p,lt_of_le_of_lt ?_ wide,rank⟩
  · refine ⟨cost.steps,cost.gain,cost.net,cost.old,cost.input,cost.output,cost.pos,?_,cost.low,
      cost.err,?_⟩
    · rw [card]; exact cost.fit
    simpa only [PaddedRows.loss,Fintype.card_fun,card] using cost.inverse
  · simpa only [RecordedRows.count,Fintype.card_prod,card] using size
  · gcongr
  · gcongr
  · rw [abs_of_nonneg x,abs_of_nonneg h₃]; gcongr
  gcongr

def Ready (W : I → Rot E) (l : Finset I) (M D : Type) [Fintype M] [Fintype D]
    (r w : ℕ) (ξ a κ ρ τ μ : ℝ) :=
  ∀ t, RankStage.Cell l t w → Test (Fin 5) M D (rel W t) r ξ a κ ρ τ μ


open Join CutSlots SlotAction SamplingExpansion DirectSumList Doubling
open SlotSpectrum CellAction BeforeMask ThresholdCell AdaptedMask
open ProperCuts MarginalRows MovingChoice ShortRemainders

variable [Nonempty M] [DecidableEq M] [Nonempty D] [DecidableEq D]
  {W : I → Rot E} {l s : Finset I} {J K : E →L[ℝ] E}
  {r m n k w i N : ℕ} {a z ε ζ e ρ τ μ δ d f y Y b₁ b₂ κ ξ χ : ℝ}
  {θ α β : ℕ → ℝ} {P Q : Submodule ℝ E} {b : OrthonormalBasis D ℝ E}
  {p q : D → ℝ} {T : (Option A → D) → ℝ} {B C : Finset A → ℝ}



def translate (W : I → Rot E) (j i : I) := (W j)⁻¹*W i

omit [FiniteDimensional ℝ E] in
theorem pairs (W : I → Rot E) (j : I) : Letters.pair (translate W j) = Letters.pair W := by
  funext i
  simp [Letters.pair,translate,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem same (W : I → Rot E) (j : I) : rel (translate W j) = rel W := by
  funext t
  rw [Letters.rel,Letters.rel,pairs]

theorem system (g : System l W J K r w ζ ε a) (j : I) (x : j ∈ l) :
    System l (translate W j) J K r w ζ ε a := by
  refine ⟨g.jk,g.cj.rebase (Subset.refl _) x,g.ck.rebase (Subset.refl _) x,?_,?_⟩
  · rw [same]
    exact g.hard
  intro t h
  rw [ScalarAxes.Allowed,pairs]
  exact g.scalar t h

omit [DecidableEq D] [Nonempty D] in
theorem frame (v : Setup W l J K r m n k θ α β ζ i s P Q b p q) (j : I) :
    Setup (translate W j) l J K r m n k θ α β ζ i s P Q b p q := by
  refine ⟨?_,v.index,v.cell,?_,?_,v.nested,?_,?_,?_,v.first,v.second⟩
  · rw [same]; exact v.stages
  · rw [same]; exact v.start
  · rw [same]; exact v.stop
  · rw [same]; exact v.middle
  · rw [same]; exact v.cap
  · rw [same]; exact v.adapt

theorem six (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q) (plan : Schedule (finrank ℝ E) r w m n k θ α β ζ)
    (order : Fintype.card A = 5) (t : normSq T = 1)
    (support : Support p T) (ne : s.Nonempty)
    (u : ∀ U ∈ rel W s, Shift (TwoFrames.matrix b U) T δ)
    (hn : 0 < N) (hb : ∀ X, 0 < B X) (hg : ∀ X, 0 < C X)
    (low1 : ∀ X : Finset A, X.card = 1 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₁)
    (low2 : ∀ X : Finset A, X.card = 2 → B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ b₂)
    (one : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε (θ i) (α i))
    (two : ∀ X : Finset A, X.card = 2 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) (β i))
    (eq : d = Fintype.card D) (test : 2*(d^2*(2*|δ|/(1/d^2))) ≤ α i)
    (pairs : Sizes T 2 z)
    (hf : 0 < f) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (term1 : 2*(2*e+20*((r:ℝ)/n)/d+8*(4*z)) ≤ y)
    (term2 : 4*(f+3*((r:ℝ)*(4/d))) ≤ y)
    (price1 : ShortRemainders.w M * b₁ ≤ Y) (price2 : ShortRemainders.w M ^ 2 * b₂ ≤ Y)
    (hm : ShortRemainders.w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : ShortRemainders.cost M D y z Y ≤ ρ)
    (spare : d*charge (2/(Fintype.card M:ℝ)) (d^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ)
    (family : Ready W l M D r w ξ χ κ ρ τ μ)
    (nonneg : 0 ≤ δ) (base : 0 ≤ κ)
    (fixed : RankStage.cost m (α i) ≤ ξ) (move : 2*δ ≤ χ)
    (spareMove : ∀ X : Finset A, X.card = 2 → SampleExit.angle X D
      (ThresholdCell.error X D N δ (C X)) (RankStage.cost m (β i)) f ≤ χ)
    (spareSize : (Fintype.card D:ℝ)^3*((4/d)/f)^4 ≤ κ) :
    ¬ Sizes T 1 κ := by
  intro h
  have pos : 0 ≤ RankStage.cost m (α i) := by
    have o := plan.pos i v.index
    unfold RankStage.cost
    positivity
  obtain ⟨j,o⟩ := ne
  have move₁ (i) (h : i ∈ s) : Shift (Family b (translate W j) i) T δ :=
    u _ (Letters.member (i:=(j,i)) (mem_product.mpr ⟨o,h⟩))
  obtain main|⟨X,twoX,alt⟩ := BlockRun.six (system g j (v.cell.1 o)) (frame v j)
    plan.price order t.le support move₁
    hn hb hg low1 low2 one two eq test pairs hf he hz hy hY h₁ h₂ term1 term2 price1
    price2 hm hρ hτ budget spare pad
  · have F := family s (cheap plan v.index.le v.cell)
    have F' : Test (Fin 5) M D (rel (translate W j) s) r ξ χ κ ρ τ μ := by rw [same]; exact F
    have len : Fintype.card A = Fintype.card (Fin 5) := by simpa using order
    exact SampleExit.original (weaken len F' pos fixed (by positivity) move base le_rfl)
      v.second v.middle.rank (frame v j).middle.fixed move₁ nonneg t h main
  rw [SixExit.pairs] at alt
  refine SampleExit.escape (r:=r) b X ?_ alt
  intro l' c
  have F := family l' (cheap plan v.index (RankStage.next v.cell
    (Letters.cell c (two X twoX).1)))
  exact weaken rfl F le_rfl (pos.trans fixed) (by unfold SampleExit.angle; positivity)
    (spareMove X twoX) (by positivity) spareSize
end Growth.SixExit
end
