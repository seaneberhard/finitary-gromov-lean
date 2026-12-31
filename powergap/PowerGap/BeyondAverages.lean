/- Growth project. Transport and restriction of the approximate linear action.
   Apache-2.0. -/
module
public import PowerGap.BeyondMarking
public import PowerGap.ScalarBlock
public import PowerGap.StableCommon
public import PowerGap.StableRefine
public import PowerGap.FrontGramProjection
public import PowerGap.ScalarNorm
public import PowerGap.PlaneBlend
public import PowerGap.Rows
public import PowerGap.RestrictedTrace

@[expose] public noncomputable section
namespace Growth.TrackedBlocks
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
def Approx (U : Γ →* Rot E) (f : F →ₗᵢ[ℝ] E) (X : Finset Γ) (J K : F →L[ℝ] F) (ε : ℝ) :=
  ∀ x ∈ X, ∃ Z : Rot F, Track f (U x) Z ε ∧ MatchingAlphabet.Linear J K Z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Group Γ] in
theorem select {I : Type} [Nonempty I] {s : Finset Γ} {p : Γ → I → Prop}
    (h : ∀ x ∈ s, ∃ y, p x y) : ∃ z : Γ → I, ∀ x ∈ s, p x (z x) := by
  have g (x) : ∃ y, x ∈ s → p x y := by
    by_cases e : x ∈ s
    · obtain ⟨y,b⟩ := h x e
      exact ⟨y,fun _ => b⟩
    exact ⟨Classical.arbitrary _,fun j => (e j).elim⟩
  exact Classical.axiomOfChoice g

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Approx.choose (h : Approx U f X J K ε) :
    ∃ A : Γ → Rot F, (∀ x ∈ X, Shadows f (U x) (A x) ε) ∧
      Central X A J ∧ Central X A K := by
  obtain ⟨A,b⟩ := select (p:=fun x y => Track f (U x) y ε ∧ MatchingAlphabet.Linear J K y) h
  exact ⟨A,fun x e => (b x e).1,fun x e => (b x e).2.1.eq,fun x e => (b x e).2.2.eq⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Approx.letter (h : Approx U f X J K ε) (l : Alphabet X) (p : 0 ≤ ε) :
    ∃ B, Correspond U f X B J K ε := by
  obtain ⟨A,b,j,k⟩ := h.choose
  let Z := X.image A
  let B := insert (1:Rot F) (Z ∪ Z⁻¹)
  have mem (y : Rot F) : y ∈ B ↔ y = 1 ∨ (∃ x ∈ X, A x = y) ∨ (∃ x ∈ X, A x = y⁻¹) := by
    simp only [B,Z,mem_insert,mem_union,mem_inv,mem_image,inv_eq_iff_eq_inv,exists_eq_right]
  have aux (y : Rot F) (e : y ∈ B) : MatchingAlphabet.Linear J K y ∧ ∃ x ∈ X, Track f (U x) y ε := by
    rcases (mem y).mp e with rfl|⟨x,g,rfl⟩|⟨x,g,v⟩
    · refine ⟨MatchingAlphabet.Linear.one ..,1,l.unit,?_⟩
      rw [map_one]
      intro x
      change ‖f x-f x‖ ≤ _
      rw [sub_self,norm_zero]
      exact mul_nonneg p (norm_nonneg _)
    · exact ⟨⟨j _ g,k _ g⟩,x,g,b x g⟩
    have r : y = (A x)⁻¹ := by rw [v,inv_inv]
    rw [r]
    exact ⟨MatchingAlphabet.Linear.inv ⟨j _ g,k _ g⟩,x⁻¹,l.inv _ g,
      by rw [map_inv];exact MovingLetters.Track.inv (b x g)⟩
  refine ⟨B,⟨mem_insert_self ..,?_⟩,p,fun x e => (aux x e).1,?_,fun x e => (aux x e).2⟩
  · intro x e
    rw [mem,inv_inv]
    rcases (mem _).mp e with rfl|u|v
    · simp
    · exact .inr (.inr u)
    exact .inr (.inl v)
  exact fun x e => ⟨_,(mem _).mpr (.inr (.inl ⟨_,e,rfl⟩)),b x e⟩
end Growth.TrackedBlocks
end
@[expose] public noncomputable section
namespace Growth.TrackedBlocks
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Approx.long (h : Approx U f X J K ε)
    (y : Γ) (v : y ∈ X^k) : ∃ Z : Rot F, Track f (U y) Z (k*ε) ∧ MatchingAlphabet.Linear J K Z := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    exact ⟨1,by simp [v,Track],MatchingAlphabet.Linear.one ..⟩
  | succ k ih =>
    rw [pow_succ] at v
    obtain ⟨a,p,b,q,rfl⟩ := mem_mul.mp v
    obtain ⟨Z,x,l⟩ := ih a p
    obtain ⟨T,y,r⟩ := h b q
    rw [Nat.cast_succ,add_mul,one_mul,map_mul]
    exact ⟨_,x.mul y,l.mul r⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Approx.follow (h : Approx U f X J K ε) (s : Y ⊆ X^k) (l : k*ε ≤ δ) :
    Approx U f Y J K δ := by
  intro y hy
  obtain ⟨Z,z,u⟩ := h.long y (s hy)
  exact ⟨Z,z.relax l,u⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Q] in
theorem compose {f' : Q →ₗᵢ[ℝ] F} {X' : Rot Q}
    (s : Shadows f O Z ε) (l : Shadows f' Z X' δ) :
    Shadows (f.comp f') O X' (ε+δ) := by
  intro x
  change ‖O (f (f' x))-f (f' (X' x))‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (Z (f' x))) _).trans ?_
  rw [←map_sub,f.norm_map,add_mul]
  exact add_le_add (by simpa using s (f' x)) (l x)

theorem reverse (s : Shadows f O Z ε) (p : 0 ≤ ε) (b : ‖T‖ ≤ 1)
    (a : commError (liftOp f T) O ≤ δ) :
    commError T Z ≤ δ+2*ε := by
  have d := add_nonneg ((norm_nonneg _).trans a) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p)
  refine ContinuousLinearMap.opNorm_le_bound _ d fun x => ?_
  change ‖T (Z x)-Z (T x)‖ ≤ _
  rw [←f.norm_map (T (Z x)-Z (T x)),map_sub]
  have bound (x) : ‖T x‖ ≤ ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) b)
  have m := ((liftOp f T*op O-op O*liftOp f T).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  change ‖liftOp f T (O (f x))-O (liftOp f T (f x))‖ ≤ _ at m
  rw [f.norm_map,lift_on] at m
  have t := s.project p (f x)
  rw [down_on,f.norm_map] at t
  have y : ‖f (T (Z x))-liftOp f T (O (f x))‖ ≤ ε*‖x‖ := by
    rw [norm_sub_rev,lift_apply,←map_sub,f.norm_map,←map_sub]
    exact (bound _).trans t
  refine (norm_sub_le_norm_sub_add_norm_sub _ (liftOp f T (O (f x))) _).trans ?_
  refine (add_le_add y ((norm_sub_le_norm_sub_add_norm_sub _ (O (f (T x))) _).trans
    (add_le_add m ((s _).trans (mul_le_mul_of_nonneg_left (bound _) p))))).trans ?_
  exact le_of_eq (by ring)
end Growth.TrackedBlocks
end
@[expose] public noncomputable section
namespace Growth.TrackedBlocks
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
def thresholdRank (c : Window) := ⌈scale c.t 2999800⌉₊

theorem rank_pos (c : Window) : 0 < thresholdRank c := Nat.ceil_pos.mpr (scale_pos ..)

theorem rank_limit (c : Window) : (thresholdRank c:ℝ) ≤ 2*scale c.t 2999800 := by
  have a := Nat.ceil_lt_add_one (scale_pos c.t 2999800).le
  have b := one_scale (NumericalWindow.positive c.time).le (by norm_num : (0:ℝ) ≤ 2999800)
  unfold thresholdRank
  linarith only [a,b]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem sub (d : ∀ x, f x ∈ H) : P.map f.toLinearMap ≤ H := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
  exact d _

omit [FiniteDimensional ℝ F] in
theorem size (d : ∀ x, f x ∈ H) : finrank ℝ F ≤ finrank ℝ H := by
  have h := Submodule.finrank_mono (sub (P:=⊤) d)
  rwa [map_rank,finrank_top] at h

theorem rigid (d : ∀ x, f x ∈ H)
    (m : SplittingTimes.Rigid c U X H i)
    (h : ∀ x ∈ X, Shadows f (U x) (A x) ε)
    (p : 0 ≤ ε) (t : τ + 2*ε ≤ SplittingTimes.tolerance c i) :
    Rigid X (fun x => op (A x)) (thresholdRank c) τ := by
  intro P y
  have v := m _ (sub (P:=P) d) (fun x hx => by
    rw [←lift_projection]
    exact ((h _ hx).commutator p P.starProjection_norm_le (y x hx)).trans t)
  rw [map_rank] at v
  rcases v with a|a
  · exact .inl (Nat.lt_ceil.mpr a)
  right
  apply Nat.lt_ceil.mpr
  have u : (finrank ℝ P:ℝ)+(finrank ℝ Pᗮ:ℝ) ≤ finrank ℝ H := by
    exact_mod_cast (P.finrank_add_finrank_orthogonal.le.trans (size d))
  linarith only [a,u]

theorem lift_fixed (h : ∀ x ∈ X, Shadows f (U x) (A x) ε)
    (p : 0 ≤ ε) (b : ‖T‖ ≤ 1) (g : Fixed X A T δ) :
    Stays U (liftOp f T) X (δ+2*ε) :=
  fun _ y => (h _ y).commutator p b (g _ y)

theorem restrict (h : ∀ x ∈ X, Shadows f (U x) (A x) ε)
    (p : 0 ≤ ε) (b : ‖T‖ ≤ 1) (g : Stays U (liftOp f T) X δ) (z : δ+2*ε ≤ η) :
    Controlled X A T η :=
  ⟨b,fun _ y => (reverse (h _ y) p b (g _ y)).trans z⟩
end Growth.TrackedBlocks
end
@[expose] public noncomputable section
namespace Growth.TrackedBlocks
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
omit [FiniteDimensional ℝ E] in
theorem Approx.restrict (d : ∀ x ∈ X, Shadows f (U x) (A x) ε)
    (e : Extension X A r g η P T)
    (small : correctionCost (finrank ℝ F) g η ≤ 1/2)
    (new : K = 0 ∨ Imaginary K ∧ P.starProjection*K = K*P.starProjection ∧
      T*K = -(K*T) ∧ Central X A K) :
    Approx U (f.comp P.subtypeₗᵢ) X (compress P T) (compress P K)
      (ε+2*correctionCost (finrank ℝ F) g η) := by
  obtain ⟨Y,s,j,b⟩ := e.adjust small
  have k : Central X Y (compress P K) := by
    rcases new with rfl|⟨i,w,p,u⟩
    · intro x hx
      have h : compress P (0 : F →L[ℝ] F) = 0 := by
        ext v
        rw [coe_compress]
        simp
      rw [h,mul_zero,zero_mul]
    exact b _ i w p u
  exact fun x hx => ⟨_,compose (d x hx) (s x hx),j _ hx,k _ hx⟩

theorem Approx.start (s : Stays U H.starProjection X ε)
    (small : ε < 1) (bound : 2*ε ≤ δ) :
    Approx U H.subtypeₗᵢ X 0 0 δ := by
  intro x hx
  obtain ⟨Y,u⟩ := CompressedTests.correct (s _ hx) small
  exact ⟨Y,MovingLetters.Track.relax u bound,Commute.zero_left _,Commute.zero_left _⟩

theorem Approx.range (d : Approx U f X J K ε) (p : 0 ≤ ε) :
    Stays U (LinearMap.range f.toLinearMap).starProjection X (2*ε) := by
  obtain ⟨A,v,_,_⟩ := d.choose
  have b := lift_fixed v p (⊤ : Submodule ℝ F).starProjection_norm_le
    (δ:=0) (by
      intro x hx
      have e : (⊤ : Submodule ℝ F).starProjection = 1 := by
        ext w
        exact Submodule.starProjection_eq_self_iff.mpr (by simp)
      rw [e,commError,one_mul,mul_one,sub_self,norm_zero])
  have eq := congrArg (fun L : Submodule ℝ E => L.starProjection)
    (show Submodule.map f.toLinearMap ⊤ = LinearMap.range f.toLinearMap by exact Submodule.map_top _)
  rw [lift_projection,zero_add] at b
  exact eq ▸ b
end Growth.TrackedBlocks
end


/- Growth project. Tolerance estimates for tracking the scalar structure.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScalarPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
def tolAt (c : Window) (i a : ℕ) := (c.B:ℝ)^a/(horizon c i:ℝ)
def err (c : Window) (a : ℕ) := ((c.B:ℝ)^a)⁻¹

theorem base (c : Window) : (10:ℝ)^15 ≤ c.B := by exact_mod_cast c.big
theorem bp (c : Window) : 0 < (c.B:ℝ) := Nat.cast_pos.mpr c.bp
theorem unit (c : Window) : 1 ≤ (c.B:ℝ) := by linarith only [base c]
theorem ep (c : Window) (i a) : 0 < tolAt c i a :=
  div_pos (pow_pos (bp _) _) (Nat.cast_pos.mpr (hp ..))
theorem rp (c : Window) (a) : 0 < err c a := inv_pos.mpr (pow_pos (bp _) _)
theorem limit (c : Window) (a) : err c a ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (unit _))

theorem monotone (c : Window) (i) (p : a ≤ b) : tolAt c i a ≤ tolAt c i b :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (unit _) p) (Nat.cast_nonneg _)
theorem anti (c : Window) (p : a ≤ b) : err c b ≤ err c a :=
  inv_anti₀ (pow_pos (bp _) _) (pow_le_pow_right₀ (unit _) p)

theorem advance (c : Window) (i a b) :
    (c.B:ℝ)^b * tolAt c i a = tolAt c i (a+b) := by
  rw [tolAt,tolAt,←mul_div_assoc,mul_comm,pow_add]
theorem next (c : Window) (i a) : (c.B:ℝ)*tolAt c i a = tolAt c i (a+1) := by
  simpa only [pow_one] using advance c i a 1
theorem first (c : Window) (i) : (c.B:ℝ)*(horizon c i:ℝ)⁻¹ = tolAt c i 1 := by
  rw [tolAt,pow_one,div_eq_mul_inv]

theorem step (c : Window) (i) (p : x ≤ 10^15) (q : a+1 ≤ b) :
    x*tolAt c i a ≤ tolAt c i b := by
  refine (mul_le_mul_of_nonneg_right (p.trans (base c)) (ep c i a).le).trans ?_
  rw [next]
  exact monotone _ _ q

theorem plus (c : Window) (i) (p : a ≤ b) :
    tolAt c i a+2*tolAt c i b ≤ tolAt c i (b+1) := by
  linarith only [monotone c i p, step c i (by norm_num : (3:ℝ) ≤ 10^15) (le_refl (b+1))]

theorem plus' (c : Window) (i) (p : a ≤ b) :
    tolAt c i b+2*tolAt c i a ≤ tolAt c i (b+1) := by
  linarith only [monotone c i p,step c i (by norm_num : (3:ℝ) ≤ 10^15) (le_refl (b+1))]

theorem brief (c : Window) (i) (p : a ≤ 100000000) :
    tolAt c i a ≤ ((c.z:ℝ)^40)⁻¹ := by
  have h := c.tower (p.trans (show 100000000 ≤ 10^10*(c.C+2) by omega))
  rw [tolAt,←one_div,div_le_div_iff₀ (Nat.cast_pos.mpr (hp ..)) (pow_pos c.pos _),one_mul]
  exact_mod_cast (c.add h).trans ((c.up (by decide)).trans ((lower c i).trans (medium ..)))

theorem tiny (c : Window) (i) (p : a ≤ 100000000) : tolAt c i a ≤ 1/10^12 := by
  have v := c.mono (by decide : 1 ≤ 40)
  rw [pow_one] at v
  exact (brief c i p).trans (by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [v,c.cast]))

theorem inside (s : NumericalWindow.Sized c) : scale c.t 3000001 ≤ (c.B:ℝ) := by
  rw [s.medium]
  exact WordScales.bound c.time (by norm_num) (by norm_num)
end Growth.ScalarPrices
end
@[expose] public noncomputable section
namespace Growth.ScalarPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
theorem errors (c : Window) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)*err c 50 ≤ err c 20 ∧ Real.sqrt ((d:ℝ)*err c 50) ≤ err c 20 := by
  have h : (d:ℝ)*err c 50 ≤ err c 40 := by
    rw [err,err,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (pow_pos (bp _) _) (pow_pos (bp _) _),one_mul]
    exact (mul_le_mul_of_nonneg_right p (by positivity)).trans (by
      rw [←pow_succ'];exact pow_le_pow_right₀ (unit _) (by decide))
  refine ⟨h.trans (anti _ (by decide)),(Real.sqrt_le_iff).mpr ⟨(rp ..).le,?_⟩⟩
  rw [err,err,inv_pow,←pow_mul,show 20*2=40 by decide]
  exact h

theorem paid (c : Window) (i a : ℕ) (p : (d:ℝ) ≤ c.B) :
    cutError d (err c 50) (tolAt c i a) ≤ tolAt c i (a+160) ∧
    correctionCost d (err c 50) (tolAt c i a) ≤ tolAt c i (a+160) := by
  have b := bp c
  have g := ep c i a
  have q := pow_le_pow_left₀ (Nat.cast_nonneg _) p 2
  have y (x : ℕ) (w : x ≤ 150) :
      (d:ℝ)^2*((c.B:ℝ)^x*(2*tolAt c i a)) ≤ 2*tolAt c i (a+152) := by
    calc
      _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^150*(2*tolAt c i a)) := by
        gcongr
        exact unit c
      _ = 2*tolAt c i (a+152) := by rw [←advance];ring
  have z : tolAt c i a*(c.B:ℝ)^50 ≤ tolAt c i (a+152) := by
    rw [mul_comm,advance];exact monotone _ _ (by omega)
  have h := step c i (by norm_num : (5:ℝ) ≤ 10^15)
    (by omega : a+152+1 ≤ a+160)
  have f := ep c i (a+152)
  unfold correctionCost cutError polarError err
  rw [inv_inv,inv_pow,inv_inv,←pow_mul,show 50*3=150 by decide]
  constructor <;> linarith only [h,y 50 (by decide),y 150 le_rfl,z,f]
end Growth.ScalarPrices
end

/- Growth project. Block restriction and selection of a scalar algebra on eleven successive orbits.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FieldWindow
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
def level (h : ℕ) := 10000*h+3
def start (r h : ℕ) := r+11*h

structure Block (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E)
    (ξ : ℕ → Γ) (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) : Prop where
  stage : h ≤ 2
  sub : ∀ x, f x ∈ H
  dim : finrank ℝ H ≤ finrank ℝ F + h*thresholdRank c
  approx : ∀ j, start r h ≤ j → j ≤ start r h+10 →
    Approx U f (orbitAt c R ξ j) J K (tolAt c i (level h))

def IsScalar (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ) :=
  ∀ j, start r h ≤ j → j ≤ start r h+10 →
    ∀ T : F →L[ℝ] F, ‖T‖ ≤ 1 →
      Stays U (liftOp f T) (orbitAt c R ξ j) (tolAt c i (level h+200)) →
      Fits T J K (thresholdRank c) (err c 20)

def Selected (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (H : Submodule ℝ E)
    (ξ : ℕ → Γ) (i r : ℕ) :=
  ∃ (h : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F),
      Block c R U H ξ i r f J K h ∧ ScalarList J K ∧ IsScalar c R U ξ i r f J K h

omit [FiniteDimensional ℝ F] in
theorem Block.size (b : Block c R U H ξ i r f J K h)
    (a : Common c S D L R σ U V H ξ i r) :
    (finrank ℝ F:ℝ) ≤ scale c.t 3000001 := by
  have p := (TrackedBlocks.size b.sub).trans (Submodule.finrank_le H)
  exact (Nat.cast_le.mpr p).trans a.input.dim

theorem room (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r) :
    3*thresholdRank c ≤ finrank ℝ H := by
  have v := NumericalWindow.more s.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (2999800:ℝ)+1 ≤ 2999999)
  have w := (rank_limit c).trans v
  have m : 3*(thresholdRank c:ℝ) ≤ (finrank ℝ H:ℝ) := by
    linarith only [w,a.height,scale_pos c.t 2999999]
  exact_mod_cast m

omit [FiniteDimensional ℝ F] in
theorem Block.room (b : Block c R U H ξ i r f J K h)
    (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r) :
    thresholdRank c ≤ finrank ℝ F := by
  have v := Nat.mul_le_mul_right (thresholdRank c) b.stage
  have m := b.dim
  have p := Growth.FieldWindow.room s a
  omega
end Growth.FieldWindow
end
@[expose] public noncomputable section
namespace Growth.FieldWindow
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
theorem Block.test (b : Block c R U H ξ i r f J K h)
    (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (low : start r h ≤ j) (high : j ≤ start r h+10)
    (d : ∀ x ∈ orbitAt c R ξ j, Shadows f (U x) (A x) (tolAt c i (level h))) :
    ScalarTest (orbitAt c R ξ j) A (thresholdRank c) (tolAt c i (level h+400))
      (tolAt c i (level h+201)) (err c 50) (err c 20) := by
  have age : level h ≤ 20003 := by have := b.stage;unfold level;omega
  unfold start at low high
  have m := b.stage
  have t := (a.at_letter (k:=j) (by omega) (by omega)).2.1
  have v := (b.size a).trans (inside s)
  have p := errors c v
  refine ⟨TrackedBlocks.rigid b.sub t d (ep ..).le ?_,rank_pos _,b.room s a,(ep ..).le,
    rp ..,limit ..,?_,p.1,p.2⟩
  · exact (plus' c i (by omega : level h ≤ level h+400)).trans
      (monotone c i (by omega : level h+400+1 ≤ 100000000))
  · exact (paid c i (level h+201) v).1.trans (monotone c i (by omega))

theorem restrict (d : ∀ x ∈ X, Shadows f (U x) (A x) (tolAt c i (level h)))
    (p : ‖T‖ ≤ 1) (e : Stays U (liftOp f T) X (tolAt c i (level h+200))) :
    Controlled X A T (tolAt c i (level h+201)) :=
  TrackedBlocks.restrict d (ep ..).le p e (plus' c i (by omega : level h ≤ level h+200))

theorem initial (a : Common c S D L R σ U V H ξ i r) :
    Block c R U H ξ i r H.subtypeₗᵢ 0 0 0 := by
  refine ⟨by decide,fun x => x.property,by simp,?_⟩
  intro j low high
  simp only [start,mul_zero,add_zero] at low high
  have p := (a.at_letter low (by omega)).2.2.1
  rw [first] at p
  exact Approx.start p ((tiny c i (by decide : 1 ≤ 100000000)).trans_lt (by norm_num))
    (step c i (by norm_num) (by decide))
end Growth.FieldWindow
end
@[expose] public noncomputable section
namespace Growth.FieldWindow
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
theorem Block.extend (b : Block c R U H ξ i r f J K h) (m : h < 2)
    (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (low : start r h ≤ j) (high : j ≤ start r h+10)
    (d : ∀ x ∈ orbitAt c R ξ j, Shadows f (U x) (A x) (tolAt c i (level h)))
    (e : Extension (orbitAt c R ξ j) A (thresholdRank c) (err c 50)
      (tolAt c i (level h+201)) P T)
    (v : J = 0 ∨ Imaginary J ∧ P.starProjection*J = J*P.starProjection ∧
      T*J = -(J*T) ∧ Central (orbitAt c R ξ j) A J) :
    Block c R U H ξ i r (f.comp P.subtypeₗᵢ) (compress P T) (compress P J) (h+1) := by
  refine ⟨m,fun x => b.sub x,?_,?_⟩
  · have p := e.small
    have z := P.finrank_add_finrank_orthogonal
    have w := b.dim
    rw [Nat.succ_mul]
    omega
  intro k down up
  unfold start at low high down up
  have u := a.endAt.list.sub a.input.first (by omega : j ≤ k) (by omega) (a.endAt.bound (by omega))
  have t := (paid c i (level h+201) ((b.size a).trans (inside s))).2
  have p := tiny c i (by unfold level;omega : level h+201+160 ≤ 100000000)
  apply (Approx.restrict d e (t.trans (p.trans (by norm_num))) v).follow u
  have z := plus c i (by omega : level h ≤ level h+201+160)
  refine (mul_le_mul_of_nonneg_left (show tolAt c i (level h)+2*correctionCost
    (finrank ℝ F) (err c 50) (tolAt c i (level h+201)) ≤ tolAt c i (level h+201+160+1)
    by linarith only [z,t]) (bp c).le).trans ?_
  rw [ScalarPrices.next]
  exact monotone c i (by unfold level;omega)
end Growth.FieldWindow
end
@[expose] public noncomputable section
namespace Growth.FieldWindow
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
theorem Block.quaternion (b : Block c R U H ξ i r f J K h)
    (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (p : Imaginary J) (q : Imaginary K) (w : K*J = -(J*K)) :
    Selected c R U H ξ i r := by
  refine ⟨h,F,_,_,_,f,J,K,b,.inr (.inr ⟨p,q,w⟩),?_⟩
  intro j l u Y t d
  obtain ⟨A,v,cj,ck⟩ := (b.approx j l u).choose
  exact (b.test s a l u v).quaternionic_case p cj q ck w (restrict v t d)

theorem Block.complex (b : Block c R U H ξ i r f J 0 1)
    (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (p : Imaginary J) :
    Selected c R U H ξ i r := by
  by_cases y : IsScalar c R U ξ i r f J 0 1
  · exact ⟨1,F,_,_,_,f,J,0,b,.inr (.inl ⟨p,rfl⟩),y⟩
  unfold IsScalar at y
  push Not at y
  obtain ⟨j,l,u,Y,t,d,z⟩ := y
  obtain ⟨A,v,cj,_⟩ := (b.approx j l u).choose
  obtain ⟨P,T,e,m,w⟩ := ((b.test s a l u v).complex_case p cj (restrict v t d)).resolve_left z
  have x := b.extend (by decide) s a l u v e (.inr ⟨p,m,w,cj⟩)
  exact x.quaternion s a e.skew.restrict (p.restrict m) (by rw [compress_anti m w,neg_neg])

theorem select_field (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r) :
    Selected c R U H ξ i r := by
  have b := initial a
  by_cases y : IsScalar c R U ξ i r H.subtypeₗᵢ 0 0 0
  · exact ⟨0,H,_,_,_,H.subtypeₗᵢ,0,0,b,.inl ⟨rfl,rfl⟩,y⟩
  unfold IsScalar at y
  push Not at y
  obtain ⟨j,l,u,Y,t,d,z⟩ := y
  obtain ⟨A,v,_,_⟩ := (b.approx j l u).choose
  obtain ⟨P,T,e⟩ := ((b.test s a l u v).real_case (restrict v t d)).resolve_left z
  have x := b.extend (by decide) s a l u v e (.inl rfl)
  have q : compress P (0 : H →L[ℝ] H) = 0 := by
    ext w
    rw [coe_compress]
    simp
  rw [q] at x
  exact x.complex s a e.skew.restrict
end Growth.FieldWindow
end

/- Growth project. Two linear exceptional spaces can be selected with uniform capture bounds.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FieldCapture
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
omit [FiniteDimensional ℝ F] in
theorem dims (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) :
    100*thresholdRank c ≤ finrank ℝ F ∧ 2*scale c.t 2999999 ≤ (finrank ℝ F:ℝ) := by
  have v := NumericalWindow.more s.high (by norm_num : (200:ℝ) ≤ 10^90)
    (by norm_num : (2999800:ℝ)+1 ≤ 2999999)
  have t := rank_limit c
  have p := Nat.mul_le_mul_right (thresholdRank c) b.stage
  have m : (finrank ℝ H:ℝ) ≤ (finrank ℝ F:ℝ)+2*(thresholdRank c:ℝ) := by
    exact_mod_cast b.dim.trans (Nat.add_le_add_left p _)
  have u : 100*(thresholdRank c:ℝ) ≤ (finrank ℝ F:ℝ) := by
    linarith only [v,t,m,a.height,scale_pos c.t 2999999]
  exact ⟨by exact_mod_cast u,by linarith only [v,t,m,a.height,scale_pos c.t 2999999]⟩

omit [FiniteDimensional ℝ F] in
theorem dimension (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) :
    (finrank ℝ F:ℝ) ≤ c.B :=
  (b.size a).trans (inside s)

theorem charge (c : Window) (p : (d:ℝ) ≤ c.B) :
    ((c.B^4:ℕ):ℝ)*((d:ℝ)*err c 10) ≤ (err c 1)^2/4 ∧
    (d:ℝ) < ((c.B^4:ℕ):ℝ)*((err c 1)^2/4) ∧
    0+(d:ℝ)*err c 3 ≤ (err c 1)^2 := by
  rw [Nat.cast_pow,err,err,err,pow_one]
  have u := bp c
  have m : (4:ℝ) < c.B := by linarith only [base c]
  constructor
  · field_simp
    have v := pow_le_pow_right₀ (unit c) (show 2 ≤ 4 by decide)
    nlinarith only [v,m,p,u]
  constructor
  · field_simp
    nlinarith
  rw [zero_add]
  field_simp
  exact p
end Growth.FieldCapture
end
@[expose] public noncomputable section
namespace Growth.FieldCapture
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
theorem fees (c : Window) (i a : ℕ) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)^2*((err c 10)⁻¹*(((c.B^4:ℕ):ℝ)*tolAt c i a)) ≤ tolAt c i (a+16) ∧
    (d:ℝ)^2*((err c 3)⁻¹*(4*tolAt c i (a+16))) ≤ tolAt c i (a+22) := by
  have y := bp c
  have z := ep c i a
  have t := ep c i (a+16)
  rw [err,err,inv_inv,inv_inv,Nat.cast_pow]
  constructor
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) p 2) (by positivity)).trans_eq ?_
    rw [←advance]
    ring
  have u : (4:ℝ) ≤ c.B := by linarith only [base c]
  calc
    _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^3*((c.B:ℝ)*tolAt c i (a+16))) := by gcongr
    _ = tolAt c i (a+22) := by rw [←advance,←advance];ring
end Growth.FieldCapture
end
@[expose] public noncomputable section
namespace Growth.FieldCapture
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
structure Caught (c : Window) (i a : ℕ) (B : Finset (Rot F))
    (J K : F →L[ℝ] F) (P : Submodule ℝ F) : Prop where
  rank : finrank ℝ P ≤ thresholdRank c
  field : forbidden J K P = P
  covers : Captures B id (thresholdRank c) (tolAt c i a) (2*err c 1) P
  fixed : Fixed B id P.starProjection (tolAt c i (a+22))

theorem choose (s : ScalarList J K) (t : ∀ x ∈ B, MatchingAlphabet.Linear J K x)
    (p : (finrank ℝ F:ℝ) ≤ c.B) (q : 100*thresholdRank c ≤ finrank ℝ F)
    (hard : Rotations.Rigid B op (thresholdRank c) (tolAt c i (a+22))) :
    ∃ P, Caught c i a B J K P := by
  have v := fees c i a p
  have u := charge c p
  have b : CaptureBudget B id (thresholdRank c) (c.B^4) (tolAt c i (a+22))
      (tolAt c i a) (err c 10) (err c 1) :=
    ⟨hard,by omega,(ep ..).le,rp ..,v.1.trans (monotone c i (by omega)),(rp ..).le,u.1,u.2.1⟩
  obtain ⟨P,r,e,f⟩ := b.stable
  obtain ⟨Q,g,x,y,z⟩ := StableRefine s (fun _ h => (t _ h).1.eq) (fun _ h => (t _ h).2.eq)
    hard (by omega) r (fun _ h => (f _ h).trans v.1) (rp c 3) v.2
  refine ⟨Q,g,x,?_,fun _ h => (y _ h).trans v.2⟩
  rw [two_mul]
  exact e.pull (rp ..).le z u.2.2
end Growth.FieldCapture
end
@[expose] public noncomputable section
namespace Growth.FieldCapture
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
theorem from_fixed (t : Correspond U f X B J K ε)
    (p : ‖T‖ ≤ 1) (d : Fixed B id T δ) :
    Stays U (liftOp f T) X (δ+2*ε) := by
  intro x hx
  obtain ⟨Y,l,g⟩ := t.left x hx
  exact Shadows.commutator g t.pos p (d Y l)

theorem to_fixed (t : Correspond U f X B J K ε)
    (p : ‖T‖ ≤ 1) (d : Stays U (liftOp f T) X δ) (v : δ+2*ε ≤ η) :
    Fixed B id T η := by
  intro Y l
  obtain ⟨x,hx,g⟩ := t.right Y l
  exact (TrackedBlocks.reverse g t.pos p (d x hx)).trans v

theorem test (b : Block c R U H ξ i r f J K h)
    (a : Common c S D L R σ U V H ξ i r)
    (low : start r h ≤ j) (high : j ≤ start r h+10)
    (t : Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (FieldWindow.level h))) :
    Rotations.Rigid B op (thresholdRank c) (tolAt c i (FieldWindow.level h+400)) := by
  have m := b.stage
  unfold start at low high
  have d := (a.at_letter (k:=j) (by omega) (by omega)).2.1
  have y := (plus' c i (by omega : FieldWindow.level h ≤ FieldWindow.level h+400)).trans
    (monotone c i (by unfold FieldWindow.level;omega : FieldWindow.level h+400+1 ≤ 100000000))
  intro P g
  have v := d _ (TrackedBlocks.sub (P:=P) b.sub) (fun x hx => by
    rw [←lift_projection]
    exact (from_fixed t P.starProjection_norm_le g x hx).trans y)
  rw [map_rank] at v
  rcases v with p|p
  · exact .inl (Nat.lt_ceil.mpr p)
  right
  apply Nat.lt_ceil.mpr
  have u : (finrank ℝ P:ℝ)+(finrank ℝ Pᗮ:ℝ) ≤ finrank ℝ H := by
    exact_mod_cast (P.finrank_add_finrank_orthogonal.le.trans (TrackedBlocks.size b.sub))
  linarith only [p,u]
end Growth.FieldCapture
end
@[expose] public noncomputable section
namespace Growth.FieldCapture
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
theorem catch_at (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (low : start r h ≤ j) (high : j ≤ start r h+10)
    (width : l ≤ 100) :
    ∃ B P, Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (FieldWindow.level h)) ∧
      Caught c i (FieldWindow.level h+l) B J K P ∧
      Stays U (liftOp f P.starProjection) (orbitAt c R ξ j) (tolAt c i (FieldWindow.level h+l+23)) := by
  have u := b.stage
  have alpha := (a.at_letter (k:=j) (by unfold start at low;omega)
    (by unfold start at high;omega)).1.alpha
  obtain ⟨B,t⟩ := (b.approx j low high).letter alpha (ep ..).le
  have y := test b a low high t
  obtain ⟨P,g⟩ := choose (a:=FieldWindow.level h+l) (i:=i) jk t.linear (dimension s a b) (dims s a b).1
    (fun Q z => y Q (fun x hx => (z x hx).trans (monotone c i (by omega))))
  exact ⟨B,P,t,g,fun _ hx => (from_fixed t P.starProjection_norm_le g.fixed _ hx).trans
    (plus' c i (by omega : FieldWindow.level h ≤ FieldWindow.level h+l+22))⟩
end Growth.FieldCapture
end

/- Growth project. The captured complement controls operators uniformly.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CommonRemainder
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open FieldWindow (level)
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
def Form (J K M : F →L[ℝ] F) :=
  ∃ a b c d : ℝ, M = (((a • (1:F →L[ℝ] F)+b • J)+c • K)+d • (J*K))

theorem Form.scaled (m : Form J K M) (s : ScalarList J K) : Scaled M := by
  obtain ⟨a,b,c,d,rfl⟩ := m
  exact s.scaled a b c d

omit [FiniteDimensional ℝ F] in
theorem Form.fixed (m : Form J K M) (z : MatchingAlphabet.Linear J K Z) :
    M*op Z = op Z*M := by
  obtain ⟨a,b,c,d,rfl⟩ := m
  have j := z.1.eq
  have k := z.2.eq
  have h : J*K*op Z = op Z*(J*K) := by rw [mul_assoc,k,←mul_assoc,j,mul_assoc]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h,j,k]

theorem scaled_lower (m : Scaled M) (x : F) : ‖M‖*‖x‖ ≤ ‖M x‖ := by
  obtain ⟨a,p,e⟩ := m
  have norm : ‖M‖^2 ≤ a := by
    rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p]
    exact mul_le_of_le_one_right p (opNorm_le_bound _ zero_le_one fun v => by simp)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← real_inner_self_eq_norm_sq (x:=M x),← M.adjoint_inner_left]
  change _ ≤ ⟪(adjoint M*M) x,x⟫_ℝ
  rw [e,smul_apply,real_inner_smul_left,one_apply_eq_self,real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right norm (sq_nonneg _)

theorem bound (m : Scaled M) (p : RankError (Y₀-M) k δ) (q : k < finrank ℝ F) :
    ‖M‖ ≤ ‖Y₀‖+δ := by
  obtain ⟨P,T,r,u,l⟩ := p
  have w : ¬Function.Injective T.toLinearMap := by
    intro h
    have i := LinearMap.finrank_le_finrank_of_injective
      (f:=T.toLinearMap.codRestrict P u)
      (fun _ _ e => h (congrArg Subtype.val e))
    omega
  obtain ⟨x,hx,ne⟩ : ∃ x, T x = 0 ∧ x ≠ 0 := by
    by_contra! g
    apply w
    intro x y h
    apply sub_eq_zero.mp
    exact g (x-y) (by rw [map_sub,show T x = T y from h,sub_self])
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  have b := ((Y₀-M-T).le_opNorm x).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  rw [sub_apply,hx,sub_zero,sub_apply,norm_sub_rev] at b
  rw [add_mul,add_comm]
  exact (scaled_lower m x).trans ((norm_le_norm_sub_add _ _).trans (add_le_add b (Y₀.le_opNorm x)))
end Growth.CommonRemainder
end
@[expose] public noncomputable section
namespace Growth.CommonRemainder
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open FieldWindow (level)
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem cut (c : Window) (p : (d:ℝ) ≤ c.B) :
    (4*err c 20)^2 + (d:ℝ)*err c 3 ≤ (2*err c 1)^2 ∧ 4*err c 20 ≤ err c 1 := by
  have m := (charge c p).2.2
  have s : 4*err c 20 ≤ err c 1 := by
    have q : (4:ℝ) ≤ c.B := by linarith only [ScalarPrices.base c]
    refine (mul_le_mul q (ScalarPrices.anti c (by decide : 2 ≤ 20)) (rp ..).le (bp c).le).trans ?_
    have b := bp c
    rw [err,err]
    field_simp
    exact le_rfl
  exact ⟨by nlinarith only [m,pow_le_pow_left₀ (by have := rp c 20;positivity) s 2,sq_nonneg (err c 1)],s⟩

theorem fee (c : Window) (i a : ℕ) (p : (d:ℝ) ≤ c.B) :
    (d:ℝ)^2*((err c 3)⁻¹*(14*tolAt c i a)) ≤ tolAt c i (a+6) := by
  have b := bp c
  have q : (14:ℝ) ≤ c.B := by linarith only [ScalarPrices.base c]
  have g := ep c i a
  rw [err,inv_inv]
  calc
    _ ≤ (c.B:ℝ)^2*((c.B:ℝ)^3*((c.B:ℝ)*tolAt c i a)) := by gcongr
    _ = tolAt c i (a+6) := by rw [←advance];ring
end Growth.CommonRemainder
end
@[expose] public noncomputable section
namespace Growth.CommonRemainder
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open FieldWindow (level)
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem away (g : Caught c i b B J K P)
    (p : (finrank ℝ F:ℝ) ≤ c.B) (q : 100*thresholdRank c ≤ finrank ℝ F)
    (hard : Rotations.Rigid B op (thresholdRank c) (tolAt c i l))
    (y : RankError T (8*thresholdRank c) (4*err c 20)) (v : ‖T‖ ≤ 7)
    (t : Fixed B id T (tolAt c i a)) (f : a+6 ≤ b) (e : b ≤ l) :
    ‖Pᗮ.starProjection*T‖ ≤ 16*err c 1 := by
  have u := rp c 1
  obtain ⟨C,_,r,z,w⟩ := Front.gram_projection y v (P:=⊥) (by simp) t
    (rp c 3) (by positivity) (cut c p).1
  have h : Fixed B id C.starProjection (tolAt c i b) := fun _ i₀ =>
    (z _ i₀).trans ((fee c i a p).trans (monotone c i f))
  have rank : finrank ℝ C ≤ thresholdRank c := by
    have m := hard C (fun _ i₀ => (h _ i₀).trans (monotone c i e))
    have := C.finrank_add_finrank_orthogonal
    omega
  apply opNorm_le_bound _ (by positivity)
  intro x
  change ‖Pᗮ.starProjection (T x)‖ ≤ _
  have j := g.covers.dual rank h (show C.starProjection (T x) ∈ C from (C.orthogonalProjectionOnto _).prop) (by positivity)
  have k := (C.norm_starProjection_apply_le (T x)).trans (T.le_opNorm x)
  have n := (Cᗮ.starProjection*T).le_opNorm x
  rw [←starProjection_add_starProjection_orthogonal (K:=C) (T x),map_add]
  refine (norm_add_le _ _).trans ((add_le_add j (Pᗮ.norm_starProjection_apply_le _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (k.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))) (by positivity))
    (n.trans (mul_le_mul_of_nonneg_right w (norm_nonneg _)))).trans_eq ?_
  ring
end Growth.CommonRemainder
end
@[expose] public noncomputable section
namespace Growth.CommonRemainder
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open FieldWindow (level)
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
theorem uniform (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h)
    (low : start r h ≤ j) (high : j ≤ start r h+10)
    (t : Correspond U f (orbitAt c R ξ j) B J K (tolAt c i (FieldWindow.level h)))
    (g : Caught c i (FieldWindow.level h+30) B J K P)
    (n : ‖T‖ ≤ 1) (v : Fixed B id T (tolAt c i (FieldWindow.level h+20))) :
    ∃ M, Form J K M ∧ ‖M‖ ≤ 2 ∧ ‖Pᗮ.starProjection*(T-M)‖ ≤ 16*err c 1 := by
  have u := (dims s a b).1
  have y := dimension s a b
  have z := (plus' c i (by omega : FieldWindow.level h ≤ FieldWindow.level h+20)).trans
    (monotone c i (by omega : FieldWindow.level h+20+1 ≤ FieldWindow.level h+200))
  obtain ⟨d,e,k,l,w⟩ := sc j low high T n (fun _ hx => (from_fixed t n v _ hx).trans z)
  let M := (((d • (1:F →L[ℝ] F)+e • J)+k • K)+l • (J*K))
  have m : Form J K M := ⟨d,e,k,l,rfl⟩
  have q := rank_pos c
  have p := bound (m.scaled jk) w (by omega)
  have small : ‖M‖ ≤ 2 := by linarith only [p,n,(cut c y).2,limit c 1]
  refine ⟨M,m,small,away g y u (FieldCapture.test b a low high t) (a:=FieldWindow.level h+20) w
    ((norm_sub_le _ _).trans (by linarith only [n,small])) ?_ (by omega) (by omega)⟩
  intro x hx
  change ‖(T-M)*op x - op x*(T-M)‖ ≤ _
  rw [sub_mul,mul_sub,sub_sub_sub_comm,m.fixed (t.linear _ hx),sub_self,sub_zero]
  exact v _ hx
end Growth.CommonRemainder
end

/- Growth project. Compression and transport past the first exceptional space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TransportCuts
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
def turn (O : Rot E) (N : E →L[ℝ] E) := op O*N*op O⁻¹

omit [FiniteDimensional ℝ E] in
theorem turn_norm (O : Rot E) (N : E →L[ℝ] E) :
    ‖turn O N‖ = ‖N‖ := by rw [turn,op_right,op_left]

theorem adj_op (O : Rot E) : adjoint (op O) = op O⁻¹ := counit O

theorem turn_adj (O : Rot E) (N : E →L[ℝ] E) :
    adjoint (turn O N) = turn O (adjoint N) := by
  rw [turn,turn,transpose_mul,transpose_mul,adj_op,adj_op,inv_inv,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem turn_move (O V : Rot E) (N : E →L[ℝ] E) :
    commError (turn O N) V = commError N (O⁻¹*V*O) := by
  have y : op O⁻¹*op O = 1 := by rw [←map_mul,inv_mul_cancel,map_one]
  rw [commError,commError,←op_left O⁻¹,←op_right O,turn,mul_sub,sub_mul,map_mul,map_mul]
  have p (D : E →L[ℝ] E) : op O⁻¹*(op O*D) = D := by rw [←mul_assoc,y,one_mul]
  simp only [mul_assoc,y,p,mul_one]

omit [FiniteDimensional ℝ E] in
theorem slide (s : Slide R X Y k c.B)
    (u : g₀ ∈ R^k) (w : Stays U N₀ Y (tolAt c i a)) :
    Stays U (turn (U g₀) N₀) X (tolAt c i (a+1)) := by
  intro x h
  rw [turn_move,←map_inv,←map_mul,←map_mul,←ScalarPrices.next]
  exact MovingLetters.advance U N₀ Y w (s _ u _ h)
end Growth.TransportCuts
end
@[expose] public noncomputable section
namespace Growth.TransportCuts
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
def pullOp (f : F →ₗᵢ[ℝ] E) (N : E →L[ℝ] E) : F →L[ℝ] F :=
  (down f).comp (N.comp (inc f))

theorem pull_apply (f : F →ₗᵢ[ℝ] E) (N : E →L[ℝ] E) (x : F) :
    pullOp f N x = down f (N (f x)) := rfl

theorem pull_norm (f : F →ₗᵢ[ℝ] E) (N : E →L[ℝ] E) : ‖pullOp f N‖ ≤ ‖N‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [pull_apply]
  exact (Rotations.down_le _ _).trans ((N.le_opNorm _).trans_eq (by rw [f.norm_map]))

theorem pull_lift (f : F →ₗᵢ[ℝ] E) (N : E →L[ℝ] E) :
    liftOp f (pullOp f N) = liftOp f 1*N*liftOp f 1 := rfl

theorem pull_error (u : Correspond U f X B J K ε)
    (b : ‖N₀‖ ≤ 1) (s : Stays U N₀ X δ) (e : δ+6*ε ≤ η) :
    Fixed B id (pullOp f N₀) η := by
  have n : ‖(1:F →L[ℝ] F)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (fun x => by simp)
  have m := (lift_norm f 1).trans n
  have h : Stays U (liftOp f 1) X (0+2*ε) := from_fixed u n (by
    intro Y _
    rw [commError,mul_one,one_mul,sub_self,norm_zero])
  have p := (norm_mul_le _ _).trans ((mul_le_mul m b (norm_nonneg _) zero_le_one).trans_eq
    (one_mul (1:ℝ)))
  refine to_fixed u ((pull_norm _ _).trans b) (δ:=δ+4*ε) ?_ (by linarith only [e])
  rw [pull_lift]
  intro x hx
  refine (commError_mul (commError_mul (h x hx) (s x hx) m b) (h x hx) p m).trans_eq ?_
  ring
end Growth.TransportCuts
end
@[expose] public noncomputable section
namespace Growth.TransportCuts
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
def crossOp (f : F →ₗᵢ[ℝ] E) (O : Rot E) (P : Submodule ℝ F) :=
  pullOp f (turn O⁻¹ (liftOp f P.starProjection))

theorem cross_norm (f : F →ₗᵢ[ℝ] E) (O : Rot E) (P : Submodule ℝ F) :
    ‖crossOp f O P‖ ≤ 1 :=
  (pull_norm _ _).trans ((turn_norm ..).le.trans ((lift_norm ..).trans P.starProjection_norm_le))

theorem cross_rank (f : F →ₗᵢ[ℝ] E) (O : Rot E) (P : Submodule ℝ F)
    (e : finrank ℝ P ≤ thresholdRank c) : RankError (crossOp f O P) (8*thresholdRank c)
      (4*err c 20) := by
  let D := (down f).comp ((op O⁻¹).comp (inc f))
  refine ⟨P.map D.toLinearMap,crossOp f O P,(finrank_map_le _ _).trans (by omega),?_,?_⟩
  · intro x
    exact ⟨_,P.starProjection_apply_mem (down f ((O⁻¹)⁻¹ (f x))),rfl⟩
  rw [sub_self,norm_zero]
  have := rp c 20
  positivity

theorem cross_sq (f : F →ₗᵢ[ℝ] E) (O : Rot E) (P : Submodule ℝ F) (x : F) :
    ⟪crossOp f O P x,x⟫_ℝ = ‖P.starProjection (down f (O (f x)))‖^2 := by
  rw [crossOp,pull_apply,turn,inv_inv]
  change ⟪adjoint (inc f) (op O⁻¹ (liftOp f P.starProjection (O (f x)))),x⟫_ℝ = _
  rw [adjoint_inner_left,←adj_op O,adjoint_inner_left,lift_apply]
  change ⟪inc f _,O (f x)⟫_ℝ = _
  rw [←adjoint_inner_right]
  exact proj_inner _ _
end Growth.TransportCuts
end
@[expose] public noncomputable section
namespace Growth.TransportCuts
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow Rotations.Sketch
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
theorem transfer (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h)
    (low : start r h ≤ j) (high : j+1 ≤ start r h+10)
    (p : finrank ℝ P ≤ thresholdRank c)
    (fixed : Stays U (liftOp f P.starProjection) (orbitAt c R ξ j)
      (tolAt c i (level h+30+23)))
    (t : Correspond U f (orbitAt c R ξ (j+1)) B J K (tolAt c i (level h)))
    (g : Caught c i (level h+70) B J K C)
    (u : g₀ ∈ R^(c.z^40)) (z : v ∈ Cᗮ) :
    ‖P.starProjection (down f (U g₀ (f v)))‖^2 ≤ 16*err c 1*‖v‖^2 := by
  have m := b.stage
  have e := a.transport (k:=j) (j:=j+1) (by unfold start at low;omega)
    (by omega) (by unfold start at high;omega)
  have y := slide e ((a.input.first.power _).inv _ u) fixed
  rw [map_inv] at y
  have d : Fixed B id (crossOp f (U g₀) P) (tolAt c i (level h+55)) := by
    apply pull_error t ((turn_norm ..).le.trans ((lift_norm ..).trans P.starProjection_norm_le)) y
    have q := step c i (by norm_num : (7:ℝ) ≤ 10^15)
      (show level h+30+23+1+1 ≤ level h+55 by omega)
    linarith only [q,monotone c i (by omega : level h ≤ level h+30+23+1)]
  have w := away g (dimension s a b) (dims s a b).1
    (FieldCapture.test b a (by omega) high t) (cross_rank f _ P p)
    ((cross_norm ..).trans (by norm_num)) d (by omega) (by omega)
  rw [←cross_sq]
  have q := real_inner_le_norm ((Cᗮ.starProjection*crossOp f (U g₀) P) v) v
  rw [mul_apply_eq_comp,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr z] at q
  exact q.trans ((mul_le_mul_of_nonneg_right (((Cᗮ.starProjection*crossOp f (U g₀) P).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right w (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
end Growth.TransportCuts
end

/- Growth project. Resolvent averaging over a finite list of rotations.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RotationMean
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
def av {V : Type} [AddCommGroup V] [Module ℝ V] (u : I → V) :=
  (Fintype.card I:ℝ)⁻¹ • ∑ i, u i

theorem mass : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos

theorem av_le {u : I → ℝ} (h : ∀ i, u i ≤ x) : av u ≤ x := by
  rw [av,smul_eq_mul,inv_mul_le_iff₀ mass]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun i _ => h i

theorem av_nonneg {u : I → ℝ} (h : ∀ i, 0 ≤ u i) : 0 ≤ av u :=
  mul_nonneg (inv_nonneg.mpr mass.le) (sum_nonneg fun i _ => h i)

theorem av_eq {u : I → ℝ} (h : ∀ i, u i = x) : av u = x := by
  simp only [av,h,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul]
  exact inv_mul_cancel_left₀ mass.ne' x

omit [Nonempty I] in
theorem av_lin {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (u : I → V) : L (av u) = av (fun i => L (u i)) := by
  rw [av,av,map_smul,map_sum]

theorem av_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : I → V}
    (h : ∀ i, ‖u i‖ ≤ x) : ‖av u‖ ≤ x := by
  have p := mass (I:=I)
  rw [av,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p]
  apply (norm_sum_le ..).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun i _ => h i

theorem one_le {u : I → ℝ} (h : ∀ i, 0 ≤ u i) (i : I) :
    u i ≤ Fintype.card I * av u := by
  rw [av,smul_eq_mul,mul_inv_cancel_left₀ mass.ne']
  exact single_le_sum (f:=u) (fun j _ => h j) (mem_univ _)

def mean (M : I → Rot E) : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun A := av (fun i => turn (M i) A)
  map_add' := by
    intro X Y
    simp only [av,turn,mul_add,add_mul,sum_add_distrib,smul_add]
  map_smul' := by
    intro t X
    simp only [av,turn,mul_smul_comm,smul_mul_assoc,RingHom.id_apply,←Finset.smul_sum]
    exact smul_comm ..
end Growth.RotationMean
end
@[expose] public noncomputable section
namespace Growth.RotationMean
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
omit [FiniteDimensional ℝ E] in
theorem norm_mean (M : I → Rot E) (A : E →L[ℝ] E) : ‖mean M A‖ ≤ ‖A‖ :=
  av_norm fun _ => (turn_norm ..).le

def Fixed (M : I → Rot E) (A C : E →L[ℝ] E) (a : ℝ) :=
  C = a • A + (1-a) • mean M C

omit [FiniteDimensional ℝ E] in
theorem Fixed.bound (v : Fixed M A C a) (p : 0 < a) (q : a ≤ 1) : ‖C‖ ≤ ‖A‖ := by
  have h : ‖C‖ ≤ ‖a • A‖ + ‖(1-a) • mean M C‖ := (congrArg norm v).le.trans (norm_add_le ..)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p.le,Real.norm_of_nonneg (sub_nonneg.mpr q)] at h
  have e := mul_le_mul_of_nonneg_left (norm_mean M C) (sub_nonneg.mpr q)
  exact le_of_mul_le_mul_left (by linarith only [e,h] : a*‖C‖ ≤ a*‖A‖) p

theorem build (M : I → Rot E) (A : E →L[ℝ] E) (p : 0 < a) (q : a ≤ 1) :
    ∃! C, Fixed M A C a := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) := LinearMap.id - (1-a) • mean M
  have e (C : E →L[ℝ] E) : Fixed M A C a ↔ L C = a • A := by
    change C = a • A + (1-a) • mean M C ↔ C - (1-a) • mean M C = _
    rw [sub_eq_iff_eq_add]
  have i : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro C h
    have j := ((show Fixed M 0 C a from by
      rw [Fixed,smul_zero,zero_add]
      exact sub_eq_zero.mp h).bound p q)
    simpa using j
  obtain ⟨C,h⟩ := (LinearMap.injective_iff_surjective.mp i) (a • A)
  exact ⟨C,(e C).mpr h,fun D w => i (((e D).mp w).trans h.symm)⟩
end Growth.RotationMean
end
@[expose] public noncomputable section
namespace Growth.RotationMean
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
theorem Fixed.symm (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1) (h : adjoint A = A) :
    adjoint C = C := by
  apply (build M A p q).unique _ f
  have e : adjoint (mean M C) = mean M (adjoint C) := by
    change adjoint (av _) = av _
    simp only [av,map_smul,map_sum,turn_adj]
  have g := congrArg (fun T => adjoint T) f
  simpa only [Fixed,map_add,map_smul,h,e] using g

omit [FiniteDimensional ℝ E] in
theorem Fixed.diff (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1) :
    ‖C-mean M C‖ ≤ 2*a*‖A‖ := by
  have l : C-mean M C = a • (A-mean M C) := by
    nth_rw 1 [f]
    module
  rw [l,norm_smul,Real.norm_of_nonneg p.le,mul_comm 2 a,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (by
    rw [two_mul];exact add_le_add le_rfl ((norm_mean ..).trans (f.bound p q)))) p.le

def dot (C : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun B := ⟪vec C,vec B⟫
  map_add' B D := by rw [vec_add,inner_add_right]
  map_smul' t B := by rw [vec_smul];exact real_inner_smul_right (vec C) (vec B) t

theorem dot_small (C B : E →L[ℝ] E) :
    dot C B ≤ finrank ℝ E * ‖C‖ * ‖B‖ := by
  refine (real_inner_le_norm (vec C) (vec B)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul (vec_bound _) (vec_bound _) (sq_nonneg _) (by positivity)).trans (by
    apply le_of_eq
    ring)
end Growth.RotationMean
end
@[expose] public noncomputable section
namespace Growth.RotationMean
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
theorem Fixed.spin [Nontrivial E] (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1) (i : I) :
    commError C (M i)^2 ≤ Fintype.card I * (4*finrank ℝ E*a*‖A‖^2) := by
  let u (j : I) := dot C (C-turn (M j) C)
  have e (j : I) : ‖vec (C-turn (M j) C)‖^2 = 2 * u j := by
    have r : ‖vec (turn (M j) C)‖^2 = ‖vec C‖^2 := by
      rw [turn,vec_scale,vec_scale,frame_right,frame_left]
    change _ = 2*⟪vec C,vec (C-turn (M j) C)⟫
    rw [vec_sub,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,r]
    ring
  have t (j : I) : 0 ≤ u j := by
    linarith only [e j,sq_nonneg ‖vec (C-turn (M j) C)‖]
  have s : av u = dot C (C-mean M C) := by
    have t : mean M C = av (fun j => turn (M j) C) := rfl
    simp only [u,map_sub,t,av_lin]
    rw [av,av,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
      mul_sub,inv_mul_cancel_left₀ mass.ne']
  have l : av u ≤ finrank ℝ E * ‖A‖ * (2*a*‖A‖) := by
    rw [s]
    exact (dot_small ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (f.bound p q) (by positivity)) (f.diff p q) (norm_nonneg _) (by positivity))
  rw [commError_as_conjugate]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec _) 2).trans ?_
  change ‖vec (C-turn (M i) C)‖^2 ≤ _
  rw [e]
  linarith only [one_le t i,mul_le_mul_of_nonneg_left l (mass (I:=I)).le]
end Growth.RotationMean
end

/- Growth project. Positivity and orbit estimates for the resolvent.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MeanAction
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
theorem below {u : I → ℝ} (h : ∀ i, x ≤ u i) : x ≤ av u := by
  rw [av,smul_eq_mul,le_inv_mul_iff₀ mass]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun i _ => h i

omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem apply_mean (f : Fixed M A C a) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    L C = a * L A + (1-a) * av (fun i => L (turn (M i) C)) := by
  have y := congrArg L f
  have z : mean M C = av (fun i => turn (M i) C) := rfl
  simpa only [z,map_add,map_smul,smul_eq_mul,av_lin] using y

omit [FiniteDimensional ℝ E] in
theorem minimum (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1)
    (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (e : ∀ i, L C ≤ L (turn (M i) C)) :
    L A ≤ L C := by
  have t := apply_mean f L
  have h := mul_le_mul_of_nonneg_left (below e) (sub_nonneg.mpr q)
  exact le_of_mul_le_mul_left (by linarith only [t,h] : a*L A ≤ a*L C) p

def quad (v : E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun N := ⟪N v,v⟫
  map_add' _ _ := by rw [add_apply,inner_add_left]
  map_smul' _ _ := by rw [smul_apply,real_inner_smul_left]; rfl

omit [FiniteDimensional ℝ E] in
theorem quad_turn (O : Rot E) (N : E →L[ℝ] E) (v : E) :
    quad v (turn O N) = quad (O.symm v) N := by
  have y := O.inner_map_map (N (O.symm v)) (O.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at y
  exact y

omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem expand (f : Fixed M A C a) (v : E) :
    quad v C = a*quad v A + (1-a)*av (fun i => quad ((M i).symm v) C) := by
  simpa only [quad_turn] using apply_mean f (quad v)
end Growth.MeanAction
end
@[expose] public noncomputable section
namespace Growth.MeanAction
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
omit [FiniteDimensional ℝ E] in
theorem quad_le (v : E) (A : E →L[ℝ] E) : |quad v A| ≤ ‖A‖*‖v‖^2 :=
  (abs_real_inner_le_norm (A v) v).trans
    ((mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)).trans_eq (by ring))

omit [FiniteDimensional ℝ E] in
theorem positive (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1)
    (h : ∀ v : E, 0 ≤ quad v A) (v : E) : 0 ≤ quad v C := by
  have e : 0 ≤ 1-a := sub_nonneg.mpr q
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one e (sub_lt_self _ p)
  have u := (t.mul_const (-(‖C‖*‖v‖^2)))
  rw [zero_mul] at u
  apply le_of_tendsto u
  apply Eventually.of_forall
  intro n
  change (1-a)^n * -(‖C‖*‖v‖^2) ≤ quad v C
  clear u
  induction n generalizing v with
  | zero =>
    rw [pow_zero,one_mul]
    exact (abs_le.mp (quad_le v C)).1
  | succ n ih =>
    have l : (1-a)^n * -(‖C‖*‖v‖^2) ≤ av (fun i => quad ((M i).symm v) C) :=
      below fun i => by simpa only [LinearIsometryEquiv.norm_map] using ih ((M i).symm v)
    rw [pow_succ',mul_assoc,expand f]
    exact (mul_le_mul_of_nonneg_left l e).trans (le_add_of_nonneg_left (mul_nonneg p.le (h v)))
end Growth.MeanAction
end
@[expose] public noncomputable section
namespace Growth.MeanAction
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
def fee (P : Submodule ℝ E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun C := realTr (C*P.starProjection)
  map_add' _ _ := by rw [add_mul,map_add]
  map_smul' _ _ := by rw [smul_mul_assoc,map_smul];rfl

omit [FiniteDimensional ℝ E] in
theorem carry (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1)
    (Y : Finset (Rot E)) (o : (1:Rot E) ∈ Y) (l : ∀ i, M i ∈ Y)
    (u : 0 ≤ x) (w : ∀ O ∈ Y^n, ‖N * op O * A‖ ≤ x) :
    ‖N * C‖ ≤ x + (1-a)^n * (‖N‖*‖A‖) := by
  induction n generalizing N with
  | zero =>
    rw [pow_zero,one_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (f.bound p q)
      (norm_nonneg _)).trans (le_add_of_nonneg_left u))
  | succ n ih =>
    have j (Q) (r : Q ∈ Y) : ‖N * op Q * C‖ ≤ x + (1-a)^n * (‖N‖*‖A‖) := by
      rw [←op_right Q N]
      apply ih
      intro O v
      rw [mul_assoc N,←map_mul]
      exact w _ (by rw [pow_succ'];exact mem_mul.mpr ⟨Q,r,O,v,rfl⟩)
    have v : ‖N*mean M C‖ ≤ x + (1-a)^n * (‖N‖*‖A‖) := by
      let L : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) := LinearMap.mul ℝ _ N
      change ‖L (av (fun i => turn (M i) C))‖ ≤ _
      rw [av_lin]
      apply av_norm
      intro i
      change ‖N*turn (M i) C‖ ≤ _
      rw [turn,←mul_assoc,←mul_assoc,op_right]
      exact j _ (l i)
    have t : ‖N*A‖ ≤ x := by simpa only [map_one,mul_one] using w 1 (one_mem_pow o)
    have z : N*C = a • (N*A) + (1-a) • (N*mean M C) := by
      nth_rw 1 [f];rw [mul_add,mul_smul_comm,mul_smul_comm]
    rw [z,pow_succ]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg p.le,Real.norm_of_nonneg (sub_nonneg.mpr q)]
    linarith only [mul_le_mul_of_nonneg_left t p.le,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr q)]
end Growth.MeanAction
end

/- Growth project. The lower spectral subspace minimizes the trace of a compression.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BottomTrace
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
theorem proj_sq (P : Submodule ℝ E) (v : E) :
    ⟪P.starProjection v,v⟫ = ‖P.starProjection v‖^2 := by
  have h := inner_starProjection_left_eq_right P (P.starProjection v) v
  rw [starProjection_eq_self_iff.mpr (starProjection_apply_mem ..),real_inner_self_eq_norm_sq] at h
  exact h

omit [DecidableEq J] in
theorem orbit_trace (O : Rot E) (P : Submodule ℝ E) (h : Diagonal e C r) :
    fee P (turn O C) = ∑ i, r i * ‖P.starProjection (O (e i))‖^2 := by
  change realTr (op O*C*op O⁻¹*P.starProjection) = _
  rw [mul_assoc (op O) C,mul_assoc,realTr_comm,mul_assoc C,mul_assoc C,realTr_comm C]
  rw [realTr_basis e]
  apply sum_congr rfl
  intro i _
  simp only [mul_apply_eq_comp,h.eval,map_smul,real_inner_smul_left]
  congr 1
  change ⟪O.symm (P.starProjection (O (e i))), e i⟫ = _
  rw [← O.inner_map_map,LinearIsometryEquiv.apply_symm_apply,proj_sq]

theorem orbit_low (O : Rot E) (h : Diagonal e C r)
    (u : ∀ i ∈ s, x ≤ r i) (w : ∀ i ∉ s, r i ≤ x) :
    fee (axis e s)ᗮ C ≤ fee (axis e s)ᗮ (turn O C) := by
  let P := (axis e s)ᗮ
  let D := C - x • (1 : E →L[ℝ] E)
  have d : Diagonal e D (fun i => r i-x) := by
    refine ⟨?_,fun i => ?_⟩
    · intro u v
      change ⟪D u,v⟫ = ⟪u,D v⟫
      unfold D
      simp only [sub_apply,smul_apply,one_apply_eq_self,inner_sub_left,inner_sub_right,
        real_inner_smul_left,real_inner_smul_right]
      exact congrArg (· - x*⟪u,v⟫) (h.symm u v)
    · unfold D;rw [sub_apply,smul_apply,one_apply_eq_self,h.eval,sub_smul]
  have m : fee P (turn 1 D) ≤ fee P (turn O D) := by
    rw [orbit_trace _ P d,orbit_trace _ P d]
    apply sum_le_sum
    intro i _
    change (r i-x)*‖P.starProjection (e i)‖^2 ≤ _
    by_cases a : i ∈ s
    · unfold P;rw [starProjection_orthogonal_val,axis_proj,ite_eq_left a,
        one_smul,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (u i a)) (sq_nonneg _)
    apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (w i a))
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_starProjection_apply_le ..).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    unfold P
    rw [starProjection_orthogonal_val,axis_proj,ite_eq_right a,zero_smul,sub_zero]
  have t : turn O D = turn O C - x • (1:E →L[ℝ] E) := by
    rw [turn,turn]
    unfold D
    rw [mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,←map_mul,mul_inv_cancel,map_one]
  have o : turn 1 D = D := by rw [turn,inv_one,map_one,one_mul,mul_one]
  rw [o,t,map_sub] at m
  rw [map_sub] at m
  exact (sub_le_sub_iff_right _).mp m
end Growth.BottomTrace
end
@[expose] public noncomputable section
namespace Growth.BottomTrace
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
theorem quad_floor (h : Diagonal e C r) (l : ∀ i, 0 ≤ r i)
    (u : ∀ i ∈ s, g ≤ r i) (v : E) :
    g*‖(axis e s).starProjection v‖^2 ≤ quad v C := by
  rw [←proj_sq]
  change g * ⟪_,_⟫ ≤ ⟪C v,v⟫
  have e₀ (D : E →L[ℝ] E) (w : E) : ⟪D w,v⟫ = ∑ i, ⟪e i,w⟫*⟪D (e i),v⟫ := by
    conv => lhs; rw [←e.sum_repr' w]
    rw [map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left]
  rw [e₀,e₀,mul_sum]
  apply sum_le_sum
  intro i _
  rw [h.eval,axis_proj,real_inner_smul_left,real_inner_smul_left]
  by_cases a : i ∈ s
  · rw [ite_eq_left a,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (u i a) (sq_nonneg ⟪e i,v⟫)]
  rw [ite_eq_right a,zero_mul,mul_zero,mul_zero]
  linarith only [mul_nonneg (l i) (sq_nonneg ⟪e i,v⟫)]
end Growth.BottomTrace
end
@[expose] public noncomputable section
namespace Growth.BottomTrace
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
structure Cut (C : E →L[ℝ] E) (g : ℝ) (P : Submodule ℝ E)
    (B : E →L[ℝ] E) : Prop extends HighCut C P B g where
  low : ∀ O, fee Pᗮ C ≤ fee Pᗮ (turn O C)
  floor : ∀ v : E, g*‖P.starProjection v‖^2 ≤ quad v C

theorem cut (r₀ : adjoint C = C) (p : 0 < g) (small : g ≤ 1) (l : ∀ v, 0 ≤ quad v C) :
    ∃ (P : Submodule ℝ E) (Q : E →L[ℝ] E), Cut C g P Q := by
  have sym : C.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪C v,w⟫ = ⟪v,C w⟫
    rw [← C.adjoint_inner_right,r₀]
  obtain ⟨b,r,h⟩ := exists_diagonal sym
  have nn (i) : 0 ≤ r i := by
    have v : 0 ≤ ⟪C (b i),b i⟫ := l _
    rwa [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one] at v
  obtain ⟨c,cp,cb,gap⟩ := empty_bin r p
  let s := univ.filter (fun i => c < r i)
  have above (i) (hi : i ∈ s) : c+g ≤ r i :=
    (gap i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
  have below (i) (hi : i ∉ s) : r i ≤ c :=
    le_of_not_gt fun x => hi (mem_filter.mpr ⟨mem_univ _,x⟩)
  have lo (i) (hi : i ∈ s) : g ≤ r i := (le_add_of_nonneg_left cp).trans (above _ hi)
  have sep : Separated s r g := by
    intro i hi j hj
    exact le_trans (by linarith [above _ hi,below _ hj] : g ≤ r i-r j) (le_abs_self _)
  have f := basis_diagonal b (roots s r)
  refine ⟨axis b s,basisOp b (roots s r),?_,fun O => orbit_low O h
    (fun i a => (le_add_of_nonneg_right p.le).trans (above i a)) below,quad_floor h nn lo⟩
  refine ⟨f.adj,?_,roots_normalize h
    (fun i hi => p.trans_le (lo _ hi)),roots_support _ _ _,?_,?_,?_⟩
  · exact signed_diagonal_bound b b _ _ f.eval (by positivity) (roots_bound p small lo)
  · rw [Fintype.card_fin] at cb
    exact roots_low h p nn fun i hi => (below _ hi).trans cb
  · intro X
    simpa only [Fintype.card_fin] using h.cut (X:=X) sep p le_rfl
  · intro X
    simpa only [Fintype.card_fin] using
      h.functional (X:=X) f (by positivity) (roots_lip p small sep lo) le_rfl

theorem Cut.cost (u : Cut C g P B) (f : Fixed M A C a) (p : 0 < a) (q : a ≤ 1) :
    fee Pᗮ A ≤ (finrank ℝ E:ℝ)^2*g := by
  have v := minimum f p q (fee Pᗮ) fun i => u.low (M i)
  exact v.trans ((le_abs_self _).trans ((realTr_bound _).trans
    ((mul_le_mul_of_nonneg_left u.lower (dR_nonneg E)).trans_eq (by
      unfold dR;ring))))
end Growth.BottomTrace
end
@[expose] public noncomputable section
namespace Growth.BottomTrace
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open InnerProductSpace

def cov (b : I → E) := av (fun i => rankOne ℝ (b i) (b i))

omit [FiniteDimensional ℝ E] [Nonempty I] in
theorem cov_eval (b : I → E) (v : E) :
    quad v (cov b) = av (fun i => ⟪v,b i⟫^2) := by
  rw [cov,av_lin]
  congr 1
  funext i
  change ⟪rankOne ℝ (b i) (b i) v,v⟫ = _
  rw [rankOne_apply,real_inner_smul_left,real_inner_comm v,sq]

omit [FiniteDimensional ℝ E] in
theorem cov_size (h : ∀ i, ‖b i‖ ≤ d) : ‖cov b‖ ≤ d^2 :=
  av_norm fun i => by rw [norm_rankOne,←sq]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

omit [Nonempty I] in
theorem cov_fee (b : I → E) (P : Submodule ℝ E) :
    fee P (cov b) = av (fun i => ‖P.starProjection (b i)‖^2) := by
  rw [cov,av_lin]
  congr 1
  funext i
  change realTr (rankOne ℝ (b i) (b i)*P.starProjection) = _
  rw [realTr_comm,ContinuousLinearMap.mul_def,comp_rankOne,realTr_rank,real_inner_comm,proj_sq]

omit [Nonempty I] in
theorem cov_adj (b : I → E) : adjoint (cov b) = cov b := by
  simp only [cov,av,map_smul,map_sum,adjoint_rankOne]

structure Data (M : I → Rot E) (b : I → E) (a g : ℝ) (P : Submodule ℝ E)
    (C : E →L[ℝ] E) : Prop where
  pos : 0 < a
  small : a ≤ 1
  fixed : Fixed M (cov b) C a
  upper : ∃ B, Cut C g P B

theorem data (M : I → Rot E) (b : I → E) (p : 0 < a) (q : a ≤ 1)
    (u : 0 < g) (w : g ≤ 1) : ∃ P C, Data M b a g P C := by
  obtain ⟨C,f,_⟩ := build M (cov b) p q
  have e := MeanAction.positive f p q (fun v => by
    rw [cov_eval]; exact av_nonneg fun i => sq_nonneg _)
  obtain ⟨P,B,k⟩ := cut (f.symm p q (cov_adj b)) u w e
  exact ⟨P,C,p,q,f,B,k⟩
end Growth.BottomTrace
end
@[expose] public noncomputable section
namespace Growth.BottomTrace
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
theorem Data.jumps (h : Data M b a g P C) (i : I) :
    ‖Pᗮ.starProjection (b i)‖^2 ≤ Fintype.card I * ((finrank ℝ E:ℝ)^2*g) := by
  obtain ⟨_,f⟩ := h.upper
  have e := f.cost h.fixed h.pos h.small
  rw [cov_fee] at e
  exact (RotationMean.one_le (fun i => sq_nonneg ‖Pᗮ.starProjection (b i)‖) i).trans
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem Cut.move [Nontrivial E] (h : Cut C g P B) (f : Fixed M A C a)
    (p : 0 < a) (q : a ≤ 1) (i : I) :
    commError P.starProjection (M i)^2 ≤
      ((finrank ℝ E:ℝ)^2*g⁻¹)^2 * (Fintype.card I * (4*finrank ℝ E*a*‖A‖^2)) := by
  have z := h.proj (op (M i))
  rw [← mul_assoc] at z
  refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (f.spin p q i) (sq_nonneg _)

theorem Data.stays [Nontrivial E] (h : Data M b a g P C) (e : ∀ i, ‖b i‖ ≤ d)
    (i : I) :
    commError P.starProjection (M i)^2 ≤
      ((finrank ℝ E:ℝ)^2*g⁻¹)^2 * (Fintype.card I * (4*finrank ℝ E*a*(d^2)^2)) := by
  obtain ⟨_,f⟩ := h.upper
  have := h.pos
  apply (f.move h.fixed h.pos h.small i).trans
  gcongr
  exact cov_size e
end Growth.BottomTrace
end
