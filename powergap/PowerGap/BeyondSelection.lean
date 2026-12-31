/- Growth project. Positivity after a partial trace, with arbitrary
   row coordinates and arbitrary real coordinate weights. Apache-2.0. -/
module
public import PowerGap.BeyondSpectral
public import PowerGap.BeyondSampling

@[expose] public noncomputable section
namespace Growth.GramOrder
open Finset Join
set_option maxHeartbeats 370000

variable {X A B J L K : Type} [Fintype J] [Fintype L] [Fintype K]
  [Fintype A] [Fintype B] {T : X → K → ℝ} {U : X → J → ℝ} {V : X → L → ℝ}
  {a b : ℝ}

def Decomp (T : X → K → ℝ) (U : X → J → ℝ) (V : X → L → ℝ) :=
  ∀ i j, gram T i j = gram U i j + gram V i j

def flatten (e : A → B → X) (q : A → B → ℝ)
    (T : X → K → ℝ) (i : A) (y : K × B) :=
  q i y.2 * T (e i y.2) y.1

omit [Fintype A] in
theorem formula (e : A → B → X) (q : A → B → ℝ) (T : X → K → ℝ) (i j : A) :
    gram (flatten e q T) i j = ∑ y, q i y * q j y * gram T (e i y) (e j y) := by
  simp only [gram,flatten,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype A] in
theorem partial_trace (e : A → B → X) (q : A → B → ℝ) (h : Decomp T U V) :
    Decomp (flatten e q T) (flatten e q U) (flatten e q V) := by
  intro i j
  simp only [formula,h _ _,mul_add,sum_add_distrib]

def power (T : A → K → ℝ) (u : A → ℝ) := ∑ y, (∑ i, T i y * u i)^2

theorem quadratic (T : A → K → ℝ) (u : A → ℝ) :
    power T u = ∑ i, ∑ j, gram T i j * (u i * u j) := by
  simp only [power,sq,gram,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dominates {T : A → K → ℝ} {U : A → J → ℝ} {V : A → L → ℝ}
    (h : Decomp T U V) (ha : 0 ≤ a) (t : Cut T a) : Cut U a := by
  suffices f : Cut (fun i j => U j i) a from reverse f ha
  intro u
  change power U u ≤ _
  have r := reverse t ha u
  change power T u ≤ _ at r
  have eq : power T u = power U u + power V u := by
    simp only [quadratic,h _ _,add_mul,sum_add_distrib]
  rw [eq] at r
  exact (le_add_of_nonneg_right (show 0 ≤ power V u by unfold power; positivity)).trans r

theorem sub (e : A → B → X) (q : A → B → ℝ) (h : Decomp T U V)
    (ha : 0 ≤ a) (t : Cut (flatten e q T) a) : Cut (flatten e q U) a :=
  dominates (partial_trace e q h) ha t

theorem column {U : A → J × B → ℝ} (h : Cut U a) (ha : 0 ≤ a) (j : J) :
    Cut (fun i y => U i (j,y)) a := by
  suffices f : Cut (fun y i => U i (j,y)) a from reverse f ha
  intro u
  have b := reverse h ha u
  rw [Fintype.sum_prod_type] at b
  exact (single_le_sum (f:=fun z => ∑ y, (∑ i, U i (z,y)*u i)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)).trans b

theorem weighted {U : A → B → ℝ} {l : ℝ} (hl : 0 < l)
    (h : Cut (fun x y => Real.sqrt l * U x y) a) : Cut U (a/l) := by
  have d := scale h (Real.sqrt l)⁻¹
  have t : Real.sqrt l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  simpa only [inv_mul_cancel_left₀ t,inv_pow,Real.sq_sqrt hl.le,div_eq_mul_inv,mul_comm a] using d

theorem individual (e : A → B → X) (q : A → B → ℝ) (h : Decomp T U V)
    (ha : 0 ≤ a) (t : Cut (flatten e q T) a)
    (j : J) (Y : A → B → ℝ) {l : ℝ} (hl : 0 < l)
    (v : ∀ x y, U (e x y) j = Real.sqrt l * Y x y) :
    Cut (fun x y => q x y * Y x y) (a/l) := by
  refine weighted hl ?_
  have z := column (sub e q h ha t) ha j
  have eq : (fun x y => flatten e q U x (j,y)) =
      (fun x y => Real.sqrt l * (q x y * Y x y)) := by
    funext x y
    simp only [flatten,v]
    ring
  exact eq ▸ z

end Growth.GramOrder
end


/- Growth project. Comparison of the upper space with the unsplit
   tensor for one-slot traces, two-slot cuts and both matrix marginals.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CutOrder
open Finset Join CutSlots SlotFilter DirectSumList Doubling SlotAction
open TraceLoss BeforeMask TraceSelection RepeatedInput GramOrder
open scoped Classical
set_option maxHeartbeats 80000

variable {D Ω J K H I : Type} [Fintype D] [Fintype Ω] [Fintype J] [Fintype K]
  [Fintype H] {q : D → ℝ} {L : J → ℝ} {U : J → (Ω → D) → ℝ}
  {T : (Ω → D) → K → ℝ} {V : (Ω → D) → H → ℝ} {a : ℝ}

def parts (L : J → ℝ) (U : J → (Ω → D) → ℝ) (x : Ω → D) (j : J) :=
  Real.sqrt (L j) * U j x

def rowBound (q : D → ℝ) (T : (Ω → D) → K → ℝ) (a : ℝ) :=
  ∀ i : Ω, ∀ c, q c = 1 → (∑ x : Ω → D, if x i = c then gram T x x else 0) ≤ a

theorem before (h : Decomp T (parts L U) V) (hw : ∀ j, 0 ≤ L j)
    (f : rowBound q T a) : Marginal q L U a := by
  intro i c b
  refine le_trans ?_ (f i c b)
  unfold entry
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [h x x]
  by_cases w : x i = c
  · simp only [ite_eq_left w]
    refine le_trans ?_ (le_add_of_nonneg_right
      (show 0 ≤ gram V x x from sum_nonneg fun _ _ => mul_self_nonneg _))
    exact sum_le_sum fun j _ => by
      change L j * (U j x)^2 ≤ parts L U x j * parts L U x j
      rw [← sq,parts,mul_pow,Real.sq_sqrt (hw j)]
  · simp [w]

def original (T : (Ω → D) → K → ℝ) (q : D → ℝ) (s : Ω → Prop) (a : ℝ) :=
  Cut (GramOrder.flatten (fun x y => splice s D (x,y))
    (fun x y => keep q (splice s D (x,y))) T) a

theorem each (h : Decomp T (parts L U) V) (ha : 0 ≤ a) {s : Ω → Prop}
    (f : original T q s a) (j : J) (l : 0 < L j) :
    Holds (compress q (U j)) s (a/L j) :=
  GramOrder.individual (fun x y => splice s D (x,y)) (fun x y => keep q (splice s D (x,y))) h ha f j (fun x y => U j (splice s D (x,y))) l (by intros; rfl)

theorem all_sizes (h : Decomp T (parts L U) V) (ha : 0 ≤ a) {n : ℕ}
    (f : ∀ s : Ω → Prop, count s = n → original T q s a) (j : J) (l : 0 < L j) :
    Sizes (compress q (U j)) n (a/L j) :=
  fun s e => each h ha (f s e) j l

theorem pairs [Nonempty D] (h : Decomp T (parts L U) V) (ha : 0 ≤ a)
    (order : Fintype.card Ω = 4) (i : Ω)
    (f : ∀ s : Ω → Prop, s i → count s = 2 → original T q s a) (j : J) (l : 0 < L j) :
    Sizes (compress q (U j)) 2 (a/L j) := by
  intro s e
  by_cases z : s i
  · exact each h ha (f s z e) j l
  have u : count (fun x => ¬s x) = 2 := by
    have r := pair_count s
    omega
  have c := opposite (each h ha (f _ z u) j l) (by positivity)
  simpa only [not_not] using c

variable [Fintype I] [DecidableEq I] {s : Finset I} {X : (Option I → D) → ℝ}
  {B : J → D → (s → D) → ℝ} {W : H → D → (s → D) → ℝ}
  {A : J → (Option s → D) → ℝ}

def initial (X : (Option I → D) → ℝ) (s : Finset I) (z : Option s → D) :=
  array X s ((extra s D).symm z)

def remainder (s : Finset I) (W : H → D → (s → D) → ℝ) (z : Option s → D) :=
  columns W ((extra s D).symm z)

theorem from_tensor (h : SplitAt X s (family L A) W) :
    Decomp (initial X s) (parts L A) (remainder s W) := by
  intro x y
  have e := h ((extra s D).symm x) ((extra s D).symm y)
  have g (v : Option s → D) :
      columns (family L A) ((extra s D).symm v) = parts L A v := by
    funext j
    simp only [columns,family,Doubling.flatten,Prod.mk.eta,Equiv.apply_symm_apply,parts]
  simpa only [initial,remainder,Join.gram,g] using e

def left (X : (Option I → D) → ℝ) (s : Finset I) (q : D → ℝ) (a : ℝ) :=
  Cut (GramOrder.flatten (fun i x => (x,i)) (fun i x => q i * allIn q s x)
    (array X s)) a

def right (X : (Option I → D) → ℝ) (s : Finset I) (q : D → ℝ) (a : ℝ) :=
  Cut (GramOrder.flatten (fun x i => (x,i)) (fun x i => q i * allIn q s x)
    (array X s)) a

theorem both (h : SplitAt X s B W) (ha : 0 ≤ a) (v : left X s q a) (w : right X s q a) :
    Cut (SignMatrix.pack (clip q B)) a ∧
    Cut (SignMatrix.pack (SignMatrix.flip (clip q B))) a :=
  by
    have h' : Decomp (array X s) (columns B) (columns W) := h
    have f := GramOrder.sub (fun i x => (x,i)) (fun i x => q i * allIn q s x) h' ha v
    have g := GramOrder.sub (fun x i => (x,i)) (fun x i => q i * allIn q s x) h' ha w
    have q₁ : SignMatrix.pack (clip q B) =
        GramOrder.flatten (fun i x => (x,i)) (fun i x => q i * allIn q s x) (columns B) :=
      by funext i y; rfl
    have q₂ : SignMatrix.pack (SignMatrix.flip (clip q B)) =
        GramOrder.flatten (fun x i => (x,i)) (fun x i => q i * allIn q s x) (columns B) :=
      by funext i y; rfl
    rw [q₁,q₂]
    exact ⟨f,g⟩

end Growth.CutOrder
end

/- Growth project. Convert the scalar space and the low spectral
   bound into a bound for a compressed pair cut. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PairInput
open Finset Join GramOrder SignMatrix ScalarResidual VariableRank
open OneInput BeforeMask RepeatedInput SamplingExpansion DirectSumList
open BGT.Gap.Power.Rotations.Sketch
set_option maxHeartbeats 300000

variable {A B J K L : Type} [Fintype J] [Fintype K] [Fintype L]
  [Fintype A] [Fintype B] {a b d r e z : ℝ} {m : ℕ}

theorem add {T : A → K → ℝ} {U : A → J → ℝ} {V : A → L → ℝ}
    (h : Decomp T U V) (ha : 0 ≤ a) (v : Cut V a) :
    Cut T (mass U+a) := by
  have hu := mass_pos U
  suffices f : Cut (fun i j => T j i) (mass U+a) from reverse f (by positivity)
  intro u
  change power T u ≤ _
  have eq : power T u = power U u + power V u := by
    simp only [quadratic,h _ _,add_mul,sum_add_distrib]
  rw [eq,add_mul]
  exact add_le_add (reverse (cut_all U) hu u) (reverse v ha u)

def observe (H : Fin m → A → B → ℝ) (U : J → A → B → ℝ)
    (j : J) (i : Fin m) (_ : Fin 1) := dot (U j) (H i)

theorem coordinates (H : Fin m → A → B → ℝ) (U : J → A → B → ℝ) (u : Flip J) :
    mass (mix (observe H U) u) = ∑ i, (dot (mix U u) (H i))^2 := by
  have w (i : Fin m) : mix (observe H U) u i 0 = dot (mix U u) (H i) := by
    simp only [mix,observe,dot,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [mass,Fin.sum_univ_one,w]

def ScalarFit (H : Fin m → A → B → ℝ) (X : A → B → ℝ) (d r e : ℝ) :=
  ∃ (Y : A → B → ℝ) (s : ℝ) (c : Fin m → ℝ), 0 ≤ s ∧
    Cut Y (d⁻¹*s) ∧ (1/2+r*d⁻¹)*s ≤ mass Y ∧
    (∑ i, c i ^ 2) ≤ s ∧ dot X Y = ∑ i, dot X (H i) * c i ∧
    Near (fun i j => X i j - Y i j) r (e * mass X)

theorem sign_fit (H : Fin m → A → B → ℝ) (U : J → A → B → ℝ)
    (u : Flip J) (v : ScalarFit H (mix U u) d r e) :
    Shape (mix U u) (mix (observe H U) u) d r e := by
  obtain ⟨Y,s,c,hs,p,q,w,l,t⟩ := v
  refine ⟨Y,s,hs,p,q,?_,t⟩
  rw [l,coordinates]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => dot (mix U u) (H i)) c).trans
    (mul_le_mul_of_nonneg_left w (by positivity))

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {s : Finset I}
  {T : (Option I → D) → ℝ} {U : J → D → (s → D) → ℝ}
  {V : L → D → (s → D) → ℝ} {q : D → ℝ}

omit [Fintype I] in
theorem signal (H : Fin m → D → (s → D) → ℝ) (u : Cut (columns U) z)
    (hz : 0 ≤ z) (f : ∀ i, mass (H i) ≤ 1) :
    ∑ j, mass (observe H U j) ≤ (m:ℝ) * z := by
  simp only [mass,Fin.sum_univ_one,observe]
  rw [sum_comm]
  have t (i : Fin m) : ∑ j, (dot (U j) (H i))^2 ≤ z := by
    have w := reverse u hz (fun x => H i x.2 x.1)
    rw [Fintype.sum_prod_type (f:=fun x : (s → D) × D => H i x.2 x.1 ^ 2)] at w
    have y : ∀ j, (∑ x : (s → D) × D, columns U x j * H i x.2 x.1) = dot (U j) (H i) := by
      intro j
      rw [Fintype.sum_prod_type,sum_comm]
      rfl
    simp only [y] at w
    rw [sum_comm (f:=fun x a => H i a x ^ 2)] at w
    exact w.trans (mul_le_of_le_one_right hz (f i))
  exact (sum_le_sum fun i _ => t i).trans_eq (by simp)

theorem scalar_test [DecidableEq J] (split : SplitAt T s U V) (hd : 0 < d)
    (x : CutOrder.left T s q (4/d)) (y : CutOrder.right T s q (4/d))
    (hz : 0 ≤ z) (u : Cut (array T s) z) (H : Fin m → D → (s → D) → ℝ)
    (f : ∀ i, mass (H i) ≤ 1) (fit : ∀ w, ScalarFit H (mix U w) d r e) :
    TraceTest q s U d r e ((m:ℝ)*z) := by
  have h : Decomp (array T s) (columns U) (columns V) := split
  obtain ⟨l,b⟩ := CutOrder.both split (by positivity) x y
  exact ⟨l,b,m,1,observe H U,signal H (dominates h hz u) hz f,fun w => sign_fit _ _ w (fit w)⟩

def restricted (T : (Option I → D) → ℝ) (q : D → ℝ) (s : Finset I)
    (a : (s → D) × D) (z : Back s D) := q a.2 * allIn q s a.1 * array T s a z

theorem masked_split (split : SplitAt T s U V) (q : D → ℝ) :
    Decomp (restricted T q s) (columns (clip q U)) (columns (clip q V)) := by
  intro i j
  let w := fun x : (s → D) × D => q x.2 * allIn q s x.1
  have h := congrArg ((w i*w j) * ·) (split i j)
  simp only [Join.gram,mul_add,mul_sum] at h
  simp only [Join.gram,restricted,columns,clip,OneInput.masked,mask]
  simp only [w,columns] at h
  simp only [mul_assoc,mul_left_comm,mul_comm] at h ⊢
  exact h

theorem bound [DecidableEq J] (split : SplitAt T s U V) (n : CutSlots.normSq T ≤ 1)
    (hq : Block q) (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e) (ha : 0 ≤ a)
    (v : Cut (columns V) a) (u : TraceTest q s U d r e z) :
    Cut (restricted T q s) (2*e + 20*r/d + 8*z + a) := by
  have c := add (masked_split split q) ha (costSmall hq v)
  have t := first_level hq split n u hd hr he
  rw [BeforeMask.total,← full] at t
  exact cut_mono c (add_le_add_left t _)

end Growth.PairInput
end

/- Splitting a selected set of tensor slots and the diagonal action
   on those slots, with the output on the selected side. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SlotSpectrum
open Finset Join LinkRotation CutSlots Doubling SlotAction SamplingExpansion
open RepeatedInput TraceSelection BeforeMask SpectralList SpectralWindow
open SpectralFactors SpectralMotion FreezeHigh
open scoped Classical
set_option maxHeartbeats 190000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J} {δ b g : ℝ}
  {R : D → D → ℝ} {W : J → D → D → ℝ}

abbrev FrontRow (s : Finset I) (D : Type) := Option s → D
abbrev TailSlot (s : Finset I) := {i // i ∉ s}

def split (s : Finset I) (D : Type) :
    (FrontRow s D × Back s D) ≃ (Option I → D) :=
  (Equiv.prodCongr (extra s D).symm (Equiv.refl _)).trans (Doubling.right (merge s D))

omit [Fintype D] in
theorem box_merge (R : D → D → ℝ) (s : Finset I) (x y : s → D) (u v : Back s D) :
    box I R (merge s D (x,u)) (merge s D (y,v)) =
      box s R x y * box (TailSlot s) R u v := by
  unfold box
  conv_lhs => rw [← prod_mul_prod_compl s]
  rw [prod_subtype s (fun i => Iff.rfl)]
  rw [show sᶜ = univ \ s by exact compl_eq_univ_sdiff s]
  rw [prod_subtype (p:=fun i => i ∉ s) (univ \ s) (fun i => by simp)]
  congr 1
  · exact prod_congr rfl fun i _ => by simp [merge,i.property]
  · exact prod_congr rfl fun i _ => by simp [merge,i.property]

omit [Fintype D] in
theorem box_split (R : D → D → ℝ) (s : Finset I) (x : FrontRow s D) (u : Back s D)
    (y : FrontRow s D) (v : Back s D) :
    box (Option I) R (split s D (x,u)) (split s D (y,v)) =
      box (Option s) R x y * box (TailSlot s) R u v := by
  obtain ⟨⟨x,a⟩,rfl⟩ := (extra s D).surjective x
  obtain ⟨⟨y,c⟩,rfl⟩ := (extra s D).surjective y
  have f (x : s → D) (a : D) (u : Back s D) :
      split s D (extra s D (x,a),u) = extra I D (merge s D (x,u),a) := by
    unfold split
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
    rfl
  rw [f,f,box_more,box_more,box_merge]
  ring

theorem norm (T : (Option I → D) → ℝ) (s : Finset I) :
    mass (CutOrder.initial T s) = normSq T :=
  measure T (split s D)

theorem shift (h : Shift R T δ) (s : Finset I) :
    let X := CutOrder.initial T s
    mass (fun a c => X a c - rotate (box (Option s) R) (box (TailSlot s) R) X a c) ≤ δ^2 := by
  intro X
  let : DecidableEq (Option I) := fun i j => Classical.propDecidable (i = j)
  have v := SlotAction.factor (box (Option s) R) (box (TailSlot s) R) (box (Option I) R)
    (split s D) (box_split R s) T
  rw [Shift,← measure _ (split s D)] at h
  refine le_trans (Eq.le ?_) h
  exact congrArg mass (funext fun i => funext fun j =>
    congrArg (fun t => X i j - t) (v i j).symm)

def action (s : Finset I) (W : J → D → D → ℝ) (i : J) := box (Option s) (W i)
def rest (s : Finset I) (W : J → D → D → ℝ) (i : J) := box (TailSlot s) (W i)

theorem box_iso (Ω : Type) [Fintype Ω] [inst : DecidableEq Ω] (h : Dot R) :
    Iso (box Ω R) := by
  have e := Subsingleton.elim inst (show DecidableEq Ω from fun i j => Classical.propDecidable (i = j))
  rw [e]
  exact orth Ω h

theorem moved (t : normSq T ≤ 1) (s : Finset I) (p : ∀ j ∈ l, Dot (W j))
    (h : ∀ j ∈ l, Shift (W j) T δ) :
    Family (CutOrder.initial T s) l (action s W) (rest s W) δ :=
  ⟨(norm T s).le.trans t,fun i a => box_iso _ (p i a),fun i a => box_iso _ (p i a),
    fun i a => shift (h i a) s⟩

variable {V : FrontRow s D → FrontRow s D → ℝ} {L : FrontRow s D → ℝ}
  {F : Finset (FrontRow s D)}

theorem high_low (h : Spec (CutOrder.initial T s) L V) (F : Finset (FrontRow s D)) :
    SplitAt T s (family (high L F) V) (family (low L F) V) := by
  intro i j
  have z := SpectralFactors.split h F (extra s D i) (extra s D j)
  simpa only [CutOrder.initial,Equiv.symm_apply_apply,gram,columns,family,
    Doubling.flatten,SpectralFactors.factor,Prod.mk.eta] using z

theorem lower (h : Spec (CutOrder.initial T s) L V) (w : Window L F b g)
    (hb : 0 < b) (hg : 0 < g) :
    Cut (columns (family (low L F) V)) (b + (Fintype.card (FrontRow s D):ℝ)*g) :=
  reindex (low_cut h w hb hg) (extra s D) (Equiv.refl _)

omit [Fintype I] in
theorem scalar_sign (u : SignMatrix.Flip (FrontRow s D)) (L : FrontRow s D → ℝ)
    (V : FrontRow s D → FrontRow s D → ℝ) :
    SignMatrix.mix (family L V) u =
    view (combination V L (fun j => BGT.Gap.Power.Rotations.Sketch.signAt u ((),j))) := rfl

end Growth.SlotSpectrum
end

/- Relative letters of a recording cell. All estimates hold on every
   ordered pair from the retained alphabet. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CellAction
open Finset Join LinkRotation SlotAction FreezeHigh FreezeList
open scoped Classical
set_option maxHeartbeats 270000

variable {Ω D J : Type} [Fintype Ω] [Fintype D] {C R S : D → D → ℝ}
  {W : J → D → D → ℝ} {l t : Finset J} {δ : ℝ}

def Compose (R S C : D → D → ℝ) :=
  ∀ i j, ∑ a, R i a * S a j = C i j

def Relative (W : J → D → D → ℝ) (t : Finset J) (S : D → D → ℝ) :=
  ∃ i ∈ t, ∃ j ∈ t, Compose (W i) S (W j)

def Steady (W : J → D → D → ℝ) (t : Finset J) (X : (Ω → D) → ℝ) (δ : ℝ) :=
  ∀ S, Relative W t S → Shift S X δ

theorem action (h : Compose R S C) (x : D → ℝ) :
    act R (act S x) = act C x := by
  funext i
  simp only [act,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,h i]

theorem layers (Ω : Type) [Fintype Ω] (h : Compose R S C) :
    Compose (box Ω R) (box Ω S) (box Ω C) := by
  intro i j
  simp only [box,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Ω => D) (fun u k => R (i u) k*S k (j u))]
  exact prod_congr rfl fun _ _ => h _ _

theorem dot_of_iso (h : Iso R) : Dot R := by
  intro i j
  let x (a : D) (b : D) := if b = a then (1:ℝ) else 0
  simpa [act,x,mul_ite,ite_mul,eq_comm] using h (x i) (x j)

theorem orthogonal (u : Dot R) (v : Dot C) (h : Compose R S C) : Dot S := by
  apply dot_of_iso
  intro x y
  rw [← SpectralList.isometry u,action h,action h]
  exact SpectralList.isometry v x y

theorem on_cell (o : ∀ j ∈ l, Dot (W j)) (f : t ⊆ l) (e : Relative W t S) : Dot S := by
  obtain ⟨i,p,j,q,h⟩ := e
  exact orthogonal (o _ (f p)) (o _ (f q)) h

theorem nonneg (A : Type) [Fintype A] (n : ℕ) (δ g : ℝ) : 0 ≤ fee A n δ g := by
  unfold fee price
  positivity

theorem steady [a : DecidableEq Ω] {X : (Ω → D) → ℝ}
    (o : ∀ j ∈ l, Dot (W j)) (f : t ⊆ l)
    (v : Small (fun i => box Ω (W i)) t X δ) (p : 0 ≤ δ) :
    Steady W t X (Real.sqrt δ) := by
  have eq := Subsingleton.elim a (show DecidableEq Ω from fun i j => Classical.propDecidable (i = j))
  rw [eq] at v
  let : DecidableEq Ω := fun i j => Classical.propDecidable (i = j)
  rintro S ⟨i,u,j,w,h⟩
  rw [Shift,Real.sq_sqrt p]
  exact relative v u w (orth Ω (o i (f u))) (action (layers Ω h))


def Pairs (W : J → D → D → ℝ) (l : Finset J) (U : J × J → D → D → ℝ) :=
  ∀ i ∈ l, ∀ j ∈ l, Compose (W i) (U (i,j)) (W j)

variable {U : J × J → D → D → ℝ} {X : (Ω → D) → ℝ}

theorem rel (u : Pairs W l U) (f : t ⊆ l) {i : J × J} (h : i ∈ t ×ˢ t) :
    Relative W t (U i) :=
  ⟨i.1,(mem_product.mp h).1,i.2,(mem_product.mp h).2,u _ (f (mem_product.mp h).1) _ (f (mem_product.mp h).2)⟩

theorem dots (o : ∀ j ∈ l, Dot (W j)) (u : Pairs W l U) (f : t ⊆ l) :
    ∀ i ∈ t ×ˢ t, Dot (U i) :=
  fun _ h => on_cell o f (rel u f h)

theorem shifts (u : Pairs W l U) (f : t ⊆ l) (v : Steady W t X δ) :
    ∀ i ∈ t ×ˢ t, Shift (U i) X δ :=
  fun _ h => v _ (rel u f h)

end Growth.CellAction
end

/- The signed test now follows from fitting one matrix per cell.
   The restriction may depend on the signs. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ThresholdCell
open Finset Join CutSlots SlotAction SamplingExpansion DirectSumList
open FreezeHigh SpectralList SpectralWindow SpectralFactors
open RepeatedInput TraceSelection BeforeMask SlotSpectrum CellAction SignMatrix
open BGT.Gap.Power.Rotations.Sketch (signAt sign_sq)
open scoped Classical
set_option maxHeartbeats 360000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J}
  {δ b g z d r e : ℝ} {q p : D → ℝ} {n m : ℕ}
  {W : J → D → D → ℝ} {V : FrontRow s D → FrontRow s D → ℝ}
  {L : FrontRow s D → ℝ} {F : Finset (FrontRow s D)}
  {H : Fin m → D → (s → D) → ℝ}

def Support (p : D → ℝ) (X : (Option I → D) → ℝ) :=
  ∀ x, p (x none) = 0 → X x = 0

def Allow (l t : Finset J) (n : ℕ) (b : ℝ) (u : ℕ) :=
  ∃ k : ℕ, (k:ℝ) ≤ 1/b ∧ t ⊆ l ∧ l.card ≤ (2*n+1)^(k^u)*t.card

def error (s : Finset I) (D : Type) [Fintype D] (n : ℕ) (δ g : ℝ) :=
  Real.sqrt (fee (FrontRow s D) n δ g)

def Fits (s : Finset I) (p : D → ℝ) (W : J → D → D → ℝ) (l : Finset J)
    (H : Fin m → D → (s → D) → ℝ) (n : ℕ) (b η d r e : ℝ) :=
  ∀ t, Allow l t n b 1 → ∀ X : FrontRow s D → ℝ, Support p X → normSq X ≤ 1 → (normSq X = 0 ∨ b ≤ normSq X) →
    Steady W t X η → PairInput.ScalarFit H (view X) d r e

omit [Fintype I] [Fintype D] in
theorem zeros (a : Support p T) {x : FrontRow s D} (f : p (x none) = 0) :
    ∀ j, CutOrder.initial T s x j = 0 := by
  intro j
  exact a _ f

theorem support (h : Spec (CutOrder.initial T s) L V) (a : Support p T)
    (F : Finset (FrontRow s D)) (σ : FrontRow s D → ℝ) :
    Support p (combination V (high L F) σ) := by
  intro x w
  exact sum_eq_zero fun i _ => by rw [high_zero h F (zeros a w) i,mul_zero]

theorem sum_norm {Ω : Type} [Fintype Ω] [a : DecidableEq Ω] (X : (Ω → D) → ℝ) :
    normSq X = ∑ i, X i ^ 2 := by
  have eq := Subsingleton.elim a (show DecidableEq Ω from fun i j => Classical.propDecidable (i = j))
  rw [eq]
  rfl

theorem size_or_zero (h : Spec (CutOrder.initial T s) L V)
    (win : Window L F b g) (σ : FrontRow s D → ℝ) (m : ∀ j, σ j ^ 2 = 1) :
    let X := combination V (high L F) σ
    normSq X = 0 ∨ b ≤ normSq X := by
  dsimp only
  rw [sum_norm,combined_mass h _ (SpectralFactors.nonneg h.nn F).1 m]
  rcases F.eq_empty_or_nonempty with rfl|⟨i,k⟩
  · left
    simp [high]
  right
  refine le_trans ?_ (single_le_sum (f:=high L F) (fun a _ =>
    (SpectralFactors.nonneg h.nn F).1 a) (mem_univ i))
  simpa [high,k] using win.large i k

theorem test (norm : normSq T ≤ 1) (a : Support p T)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (h : Spec (CutOrder.initial T s) L V) (win : Window L F b g)
    (hn : 0 < n) (hb : 0 < b) (hg : 0 < g)
    (fit : Fits s p W l H n b (error s D n δ g) d r e) :
    ∀ z, PairInput.ScalarFit H (mix (family (high L F) V) z) d r e := by
  intro z
  rw [scalar_sign]
  let σ := fun j => signAt z ((),j)
  have m : ∀ j, (σ j)^2 = 1 := fun j => by rw [sq];exact sign_sq _ _
  have f := moved norm s o u
  obtain ⟨t,v,k,w⟩ := signed f h win hg hn m
  refine fit t ⟨F.card,SpectralFactors.size h win hb f.unit,v,by simpa only [pow_one] using k⟩ _
    (support h a F σ) (by rw [sum_norm]; exact (combined h f.unit F m).1)
    (size_or_zero h win σ m) ?_
  exact steady o v w (CellAction.nonneg _ _ _ _)

theorem first (norm : normSq T ≤ 1) (a : Support p T)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (h : Spec (CutOrder.initial T s) L V) (win : Window L F b g)
    (hn : 0 < n) (hb : 0 < b) (hg : 0 < g)
    (fit : Fits s p W l H n b (error s D n δ g) d r e)
    (f : ∀ i, mass (H i) ≤ 1) (hd : 0 < d) (hz : 0 ≤ z)
    (v : Cut (array T s) z) (x : CutOrder.left T s q (4/d))
    (y : CutOrder.right T s q (4/d)) :
    TraceTest q s (family (high L F) V) d r e ((m:ℝ)*z) :=
  PairInput.scalar_test (high_low h F) hd x y hz v _ f (test norm a o u h win hn hb hg fit)

end Growth.ThresholdCell
end

/- A simultaneous capture estimate for the high space implies the
   required one-slot bound in a common mask. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SingleCapture
open Finset Join LinkRotation SpectralList SpectralWindow SpectralFactors
open SpectralMotion FreezeHigh DirectSumList GramOrder
open scoped Classical
set_option maxHeartbeats 390000

variable {A B J : Type} [Fintype A] [Fintype B] {X : A → B → ℝ}
  {L : A → ℝ} {V : A → A → ℝ} {b c g e δ d : ℝ} {s : Finset A}
  {l : Finset J} {W : J → A → A → ℝ} {Z : J → B → B → ℝ} {q : A → ℝ}

def Captures (W : J → A → A → ℝ) (l : Finset J) (q : A → ℝ) (η e : ℝ) :=
  ∀ V, SlotAction.Dot V → SlotAction.Dot (SpectralList.swap V) →
    ∀ s : Finset A, 2*s.card ≤ Fintype.card A →
    (∀ i ∈ l, Stable V s (W i) η) → ∀ j ∈ s, ∑ a, (q a * V j a)^2 ≤ e

def keep (q : A → ℝ) (X : A → B → ℝ) (i : A) (j : B) := q i * X i j

theorem contract (hq : Block q) (h : Cut X c) :
    Cut (keep q X) c := by
  intro x
  refine le_trans (sum_le_sum fun i _ => ?_) (h x)
  rcases hq i with u|u <;> simp [keep,u,sq_nonneg]

omit [Fintype A] in
theorem form (q : A → ℝ) (X : A → B → ℝ) (x y : A) :
    gram (keep q X) x y = q x * q y * gram X x y := by
  simp only [keep,gram,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sum_bound (h : Spec X L V) (t : mass X ≤ 1) (he : 0 ≤ e)
    (cap : ∀ j ∈ s, ∑ a, (q a * V j a)^2 ≤ e) :
    mass (keep q (factor V (high L s))) ≤ e := by
  rw [mass,sum_comm]
  have p : ∀ j, 0 ≤ high L s j := (nonneg h.nn s).1
  have a : ∀ j, (∑ i, keep q (factor V (high L s)) i j ^ 2) ≤ high L s j * e := by
    intro j
    by_cases k : j ∈ s
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap _ k) (p _))
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp only [keep,factor,mul_pow,Real.sq_sqrt (p _)]
      exact le_of_eq (by ring)
    · simp [keep,factor,high,k]
  refine (sum_le_sum fun j _ => a j).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left he ((sum_high h s).trans t)

theorem bound (h : Spec X L V) (w : Window L s b g) (t : mass X ≤ 1)
    (hb : 0 < b) (hg : 0 < g) (he : 0 ≤ e) (hq : Block q)
    (cap : ∀ j ∈ s, ∑ a, (q a * V j a)^2 ≤ e) :
    Cut (keep q X) (e + (b + (Fintype.card A:ℝ)*g)) := by
  have z : Decomp (keep q X) (keep q (factor V (high L s))) (keep q (factor V (low L s))) := by
    intro i j
    rw [form,form,form,← mul_add,SpectralFactors.split h s]
  exact cut_mono (PairInput.add z (by positivity) (contract hq (low_cut h w hb hg)))
    (add_le_add_left (sum_bound h t he cap) _)

theorem half (h : Spec X L V) (w : Window L s (2/(Fintype.card A:ℝ)) g)
    (t : mass X ≤ 1) [Nonempty A] : 2*s.card ≤ Fintype.card A := by
  have u := SpectralFactors.size h w (by positivity) t
  rw [div_div_eq_mul_div,one_mul] at u
  have a := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp u
  rw [mul_comm] at a
  exact_mod_cast a

theorem one_slot [Nonempty A] (f : Family X l W Z δ) (hq : Block q)
    (u : d = Fintype.card A) (he : 0 ≤ e) (a : e ≤ 1/d)
    (cap : Captures W l q (2*|δ|/(1/d^2)) e) :
    Cut (keep q X) (4/d) := by
  have pos : 0 < d := by rw [u];positivity
  obtain ⟨L,V,h⟩ := SpectralList.spectrum X
  obtain ⟨s,w⟩ := exists_window L (2/d) (by positivity : 0 < 1/d^2)
  have p : 2*s.card ≤ Fintype.card A := by
    subst d
    exact half h w f.unit
  refine cut_mono (bound h w f.unit (by positivity) (by positivity) he hq
    (cap V h.cols h.rows s p (all_stable f h w (by positivity)))) ?_
  rw [← u]
  refine (add_le_add_left a _).trans (le_of_eq ?_)
  field_simp
  ring

end Growth.SingleCapture
end

/- The one-slot capture lemma applies directly to each coordinate
   of a tensor, with one choice of the mask. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CaptureSlot
open Finset Join LinkRotation CutSlots SlotAction DirectSumList
open SingleCapture FreezeHigh
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω D J : Type} [Fintype Ω] [Fintype D] {X : (Ω → D) → ℝ}
  {p : D → ℝ} {e δ d : ℝ} {l : Finset J} {W : J → D → D → ℝ}
  {R : D → D → ℝ}

abbrev Other (i : Ω) := {j // j ≠ i}
def split (i : Ω) (D : Type) := (Equiv.funSplitAt i D).symm

omit [Fintype Ω] [Fintype D] in
theorem first (i : Ω) (a : D) (x : Other i → D) : split i D (a,x) i = a :=
  congrArg Prod.fst ((Equiv.funSplitAt i D).apply_symm_apply (a,x))

omit [Fintype Ω] [Fintype D] in
theorem rest (i : Ω) (a : D) (x : Other i → D) (j : Other i) :
    split i D (a,x) j.val = x j :=
  congrArg (fun y => y.2 j) ((Equiv.funSplitAt i D).apply_symm_apply (a,x))

omit [Fintype Ω] in
theorem separated (i : Ω) (D : Type) : Split (fun j => j = i) (split i D) := by
  constructor
  · rintro _ rfl a x y
    rw [first,first]
  · intro j q a b x
    exact (rest i a x ⟨j,q⟩).trans (rest i b x ⟨j,q⟩).symm

omit [Fintype D] in
theorem box_coord (i : Ω) (R : D → D → ℝ) (a : D) (x : Other i → D)
    (b : D) (y : Other i → D) :
    box Ω R (split i D (a,x)) (split i D (b,y)) =
      R a b * box (Other i) R x y := by
  rw [box,← mul_prod_erase _ _ (mem_univ i),first,first,box]
  rw [prod_subtype (p:=fun j => j ≠ i) (univ.erase i) (fun j => by simp)]
  exact congrArg (R a b * ·) (prod_congr rfl fun j _ => by rw [rest i a x j,rest i b y j])

def matrix (X : (Ω → D) → ℝ) (i : Ω) (a : D) (x : Other i → D) :=
  X (split i D (a,x))

theorem shift (h : Shift R X δ) (i : Ω) :
    mass (fun a c => matrix X i a c - rotate R (box (Other i) R) (matrix X i) a c) ≤ δ^2 := by
  have v := factor R (box (Other i) R) (box Ω R) (split i D) (box_coord i R) X
  rw [Shift,← measure _ (split i D)] at h
  refine le_trans (Eq.le ?_) h
  exact congrArg mass (funext fun a => funext fun c =>
    congrArg (fun t => matrix X i a c - t) (v a c).symm)

theorem family (t : normSq X ≤ 1) (o : ∀ j ∈ l, Dot (W j))
    (m : ∀ j ∈ l, Shift (W j) X δ) (i : Ω) :
    Family (matrix X i) l W (fun j => box (Other i) (W j)) δ :=
  ⟨(measure X (split i D)).le.trans t,fun j a => SpectralList.isometry (o j a),
    fun j a => SlotSpectrum.box_iso _ (o j a),fun j a => shift (m j a) i⟩

theorem single [Nonempty D] (t : normSq X ≤ 1) (o : ∀ j ∈ l, Dot (W j))
    (m : ∀ j ∈ l, Shift (W j) X δ) (hp : Block p)
    (u : d = Fintype.card D) (he : 0 ≤ e) (a : e ≤ 1/d)
    (cap : Captures W l p (2*|δ|/(1/d^2)) e) (i : Ω) :
    Holds (SlotFilter.one p i X) (fun j => j = i) (4/d) := by
  apply CutSlots.store _ (separated i D)
  have r := one_slot (family t o m i) hp u he a cap
  simpa only [SlotFilter.one,first] using! r

end Growth.CaptureSlot
end

/- A capturing subspace chosen after a restriction can depend on
   the cell. Re-diagonalize it by changing frames inside the
   retained block. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ChangeFrame
open Finset Join LinkRotation SlotAction CutSlots SlotFilter CellAction
open TraceLoss TraceSelection MovingMask CutOrder GramOrder
open scoped Classical
set_option maxHeartbeats 340000

variable {D Ω J A K H : Type} [Fintype D] [Fintype Ω] [Fintype J]
  [Fintype A] [Fintype K] [Fintype H] {δ a : ℝ} {q : D → ℝ}
  {Q R S : D → D → ℝ} {X : (Ω → D) → ℝ}

def Admits (q : D → ℝ) (Q : D → D → ℝ) := Dot Q ∧ Almost q Q 0
def Conj (Q R S : D → D → ℝ) := ∃ C, Compose Q R C ∧ Compose S Q C
def turn (Q : D → D → ℝ) (X : (Ω → D) → ℝ) := act (box Ω Q) X
def lift (Q : D → D → ℝ) (U : J → (Ω → D) → ℝ) (j : J) := turn Q (U j)

theorem unit (u : Dot Q) (X : (Ω → D) → ℝ) :
    normSq (turn Q X) = normSq X := FreezeList.energy (orth Ω u) X

theorem act_sub (U : A → A → ℝ) (X Y : A → ℝ) :
    act U (fun i => X i - Y i) = fun i => act U X i - act U Y i := by
  funext i
  simp only [act,mul_sub,sum_sub_distrib]

theorem transfer (c : Conj Q R S) (X : (Ω → D) → ℝ) :
    act (box Ω S) (turn Q X) = turn Q (act (box Ω R) X) := by
  obtain ⟨C,p,r⟩ := c
  exact (CellAction.action (layers Ω r) X).trans (CellAction.action (layers Ω p) X).symm

theorem move (u : Dot Q) (c : Conj Q R S) (t : Shift R X δ) : Shift S (turn Q X) δ := by
  unfold Shift
  simp only [transfer c]
  unfold turn
  rw [← act_sub]
  exact (unit u _).le.trans t

theorem commute (b : DirectSumList.Block q) (h : Admits q Q) (X : (Ω → D) → ℝ) :
    compress q (turn Q X) = turn Q (compress q X) := by
  funext i
  unfold turn compress act
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have z := pointwise h.1 b h.2 le_rfl i j
  rw [abs_nonpos_iff] at z
  unfold MovingMask.error at z
  linear_combination X j * z

theorem preserved (b : DirectSumList.Block q) (h : Admits q Q)
    (L : J → ℝ) (U : J → (Ω → D) → ℝ) :
    TraceLoss.trace L (lift Q U) q = TraceLoss.trace L U q := by
  simp only [TraceLoss.trace,lift,commute b h,unit h.1]

def transform (R : A → A → ℝ) (T : A → K → ℝ) := LinkRotation.row R T

theorem gram_turn (R : A → A → ℝ) (T : A → K → ℝ) (i j : A) :
    gram (transform R T) i j = rotate R R (gram T) i j := by
  rw [form]
  simp only [transform,gram,LinkRotation.row,act,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem decompose {T : A → K → ℝ} {U : A → J → ℝ} {V : A → H → ℝ}
    (h : Decomp T U V) (R : A → A → ℝ) :
    Decomp (transform R T) (transform R U) (transform R V) := by
  intro i j
  simp only [gram_turn,rotate,LinkRotation.row,act,h _ _,mul_add,sum_add_distrib]

def Rows (q : D → ℝ) (T : (Ω → D) → K → ℝ) (a : ℝ) :=
  ∀ Q, Admits q Q → rowBound q (transform (box Ω Q) T) a

theorem before_turn {T : (Ω → D) → K → ℝ} {V : (Ω → D) → H → ℝ}
    {L : J → ℝ} {U : J → (Ω → D) → ℝ}
    (h : Decomp T (parts L U) V) (c : ∀ i, 0 ≤ L i)
    (w : Rows q T a) (u : Admits q Q) : Marginal q L (lift Q U) a := by
  have eq : transform (box Ω Q) (parts L U) = parts L (lift Q U) := by
    funext x j
    simp only [transform,parts,lift,turn,LinkRotation.row,act,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have g := decompose h (box Ω Q)
  rw [eq] at g
  exact before g c (w Q u)

end Growth.ChangeFrame
end

/- Build the narrower mask on one cell for every vector in the
   spectral list with positive upper weight. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AdaptedMask
open Finset Join CutSlots SlotAction DirectSumList
open FreezeHigh SpectralList SpectralWindow SpectralFactors
open RepeatedInput TraceSelection BeforeMask SlotSpectrum CellAction
open TraceLoss SingleCapture ThresholdCell
open ChangeFrame MovingMask
open scoped Classical
set_option maxHeartbeats 470000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J}
  {δ b g d e a r η ζ : ℝ} {q p : D → ℝ} {n : ℕ}
  {W : J → D → D → ℝ} {V : FrontRow s D → FrontRow s D → ℝ}
  {L : FrontRow s D → ℝ} {F : Finset (FrontRow s D)}
  {U : J × J → D → D → ℝ}

def Narrow (q : D → ℝ) (U : J × J → D → D → ℝ) (l : Finset J)
    (n : ℕ) (b η d e r ζ : ℝ) :=
  ∀ t, Allow l t n b 2 → ∃ p Q, ∃ B : J × J → D → D → ℝ, Admits q Q ∧ Block p ∧ Nested p q ∧ (∑ i, (q i - p i)) ≤ r ∧
    (∀ i ∈ t ×ˢ t, Dot (B i) ∧ Conj Q (U i) (B i) ∧ Almost p (B i) ζ) ∧
    Captures B (t ×ˢ t) p (2*|η|/(1/d^2)) e

theorem basis (u : normSq T ≤ 1) (o : ∀ j ∈ l, Dot (W j))
    (m : ∀ j ∈ l, Shift (W j) T δ)
    (h : Spec (CutOrder.initial T s) L V) (win : Window L F b g)
    (hn : 0 < n) (hb : 0 < b) (hg : 0 < g) :
    ∃ t, Allow l t n b 2 ∧ ∀ j, 0 < high L F j →
      Steady W t (V j) (ThresholdCell.error s D n δ g) := by
  have f := SlotSpectrum.moved u s o m
  obtain ⟨t,v,k,w⟩ := FreezeHigh.basis f h win hg hn
  refine ⟨t,⟨F.card,SpectralFactors.size h win hb f.unit,v,k⟩,?_⟩
  exact fun j a => steady o v (w j a) (CellAction.nonneg _ _ _ _)

theorem unit (h : Spec (CutOrder.initial T s) L V) (j : FrontRow s D) :
    normSq (V j) = 1 := by
  rw [sum_norm]
  exact rows_unit h j

theorem obtain_mask [Nonempty D] (u : normSq T ≤ 1) (o : ∀ j ∈ l, Dot (W j))
    (m : ∀ j ∈ l, Shift (W j) T δ)
    (h : Spec (CutOrder.initial T s) L V) (win : Window L F b g)
    (hn : 0 < n) (hb : 0 < b) (hg : 0 < g)
    (orig : Rows q (CutOrder.initial T s) a)
    (rel : Pairs W l U) (eq : d = Fintype.card D) (he : 0 ≤ e) (v : e ≤ 1/d)
    (cap : Narrow q U l n b (ThresholdCell.error s D n δ g) d e r ζ) :
    ∃ t p Q, ∃ B : J × J → D → D → ℝ, Allow l t n b 2 ∧ Admits q Q ∧
      (∀ i ∈ t ×ˢ t, Dot (B i) ∧ Conj Q (U i) (B i) ∧ Almost p (B i) ζ) ∧
      Tighten p q (high L F) (ChangeFrame.lift Q V) a r (4/d) ∧
      ∀ j, 0 < high L F j → ∀ i ∈ t ×ˢ t,
        Shift (B i) (turn Q (V j)) (ThresholdCell.error s D n δ g) := by
  obtain ⟨t,k,w⟩ := basis u o m h win hn hb hg
  obtain ⟨p,Q,B,adm,bp,sub,rank,cc,c⟩ := cap t k
  have f : t ⊆ l := k.choose_spec.2.1
  have nn := (SpectralFactors.nonneg h.nn F).1
  have z := before_turn (CutOrder.from_tensor (high_low h F)) nn orig adm
  have eqn (j : FrontRow s D) : normSq (turn Q (V j)) ≤ 1 :=
    ((ChangeFrame.unit adm.1 _).trans (unit h j)).le
  have sh (j : FrontRow s D) (hj : 0 < high L F j) (i : J × J) (s₀ : i ∈ t ×ˢ t) :
      Shift (B i) (turn Q (V j)) (ThresholdCell.error s D n δ g) :=
    move adm.1 (cc i s₀).2.1 (shifts rel f (w j hj) i s₀)
  refine ⟨t,p,Q,B,k,adm,cc,⟨bp,sub,rank,nn,(sum_high h _).trans ((SlotSpectrum.norm _ _).le.trans u),
    fun j _ => eqn j,z,?_⟩,sh⟩
  exact fun j a => CaptureSlot.single (eqn j) (fun i h => (cc i h).1)
    (sh j a) bp eq he v c

end Growth.AdaptedMask
end

/- Growth project. A six-slot alternative. The second level of a
   covariance split either costs little or supplies another tensor on
   which the sampling estimate holds simultaneously for every mask.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SixChoice
open Finset Join CutSlots Doubling SlotFilter TraceLoss DirectSumList
open TraceSelection BeforeMask RepeatedInput ShortRemainders MixedCost SamplingExpansion
open ProperCuts
open scoped Classical
set_option maxHeartbeats 510000

variable {I D Ω M : Type} [Fintype D] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype M] {q : D → ℝ} {T : (Option I → D) → ℝ} {a : ℝ}

theorem side (hq : Block q) (ha : 0 ≤ a) {X : (Ω → D) → ℝ}
    (i : Ω) {s : Ω → Prop} (c : Holds X s a) :
    Holds (one q i X) s a := by
  intro v
  by_cases w : s i
  · refine le_trans (sum_le_sum fun u _ => ?_) (c v)
    have f : ∀ y, splice s D (u,y) i = u ⟨i,w⟩ := by
      intro y
      simp [splice,w]
    rcases hq (u ⟨i,w⟩) with j|j <;> simp [one,f,j,sq_nonneg]
  · let b : Rear s D → ℝ := fun y => q (y ⟨i,w⟩) * v y
    have f : ∀ u y, splice s D (u,y) i = y ⟨i,w⟩ := by
      intro u y
      simp [splice,w]
    refine le_trans ?_ ((c b).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) ha))
    · refine sum_le_sum fun u _ => ?_
      apply le_of_eq
      congr 1
      refine sum_congr rfl fun j _ => ?_
      simp only [one,f,b]
      ring
    · intro y _
      rcases hq (y ⟨i,w⟩) with j|j <;> simp [b,j,sq_nonneg]

omit [DecidableEq I] in
theorem project (hq : Block q) (ha : 0 ≤ a) {n : ℕ} (c : Sizes T n a) :
    Sizes (BeforeMask.output q T) n a :=
  fun s z => side hq ha none (c s z)

omit [DecidableEq I] in
theorem norm (hq : Block q) : normSq (BeforeMask.output q T) ≤ normSq T := by
  refine sum_le_sum fun x _ => ?_
  rcases hq (x none) with j|j <;> simp [BeforeMask.output,j,sq_nonneg]

variable {J K : Finset I → Type} [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
  [∀ s, DecidableEq (J s)] {X : Factors D D J} {Y : Factors D D K}
  {p : Finset I → D → ℝ} {L : ∀ s, J s → ℝ}
  {V : ∀ s, J s → (Option s → D) → ℝ}
  {b d r e z g y u v f c l τ μ ρ : ℝ}

structure Test (M : Type) [Fintype M] (q : D → ℝ)
    (T : (Option I → D) → ℝ) (X : Factors D D J) (Y : Factors D D K)
    (p : Finset I → D → ℝ) (L : ∀ s, J s → ℝ) (V : ∀ s, J s → (Option s → D) → ℝ)
    (a b d r e z g y u v f c l : ℝ) : Prop where
  split : ∀ t ∈ nonvoid I, t.card ≤ 2 → SplitAt T t (X t) (Y t)
  lower_one : ∀ t, t.card = 1 → Cut (columns (Y t)) a
  lower_two : ∀ t, t.card = 2 → Cut (columns (Y t)) b
  one : ∀ t, t.card = 1 → TraceTest q t (X t) d r e z
  two : ∀ t, t.card = 2 → X t = family (L t) (V t)
  mask : ∀ t, t.card = 2 → Tighten (p t) q (L t) (V t) u v c
  cap : 2 * (2*e + 20*r/d + 8*z) ≤ g
  cap2 : 4 * (f + 3*(v*u)) ≤ g
  room1 : w M * a ≤ y
  room2 : w M ^ 2 * b ≤ y
  pair : Sizes T 2 l

variable [DecidableEq D] [Nonempty D] [Nonempty M] [DecidableEq M]

theorem six (order : Fintype.card I = 5) (hq : Block q) (n : normSq T ≤ 1)
    (h : Test M q T X Y p L V a b d r e z g y u v f c l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hg : 0 ≤ g) (hy : 0 ≤ y) (hu : 0 ≤ u) (hf : 0 < f) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (hm : w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (room : ShortRemainders.cost M D g l y ≤ ρ)
    (spare : let d' : ℝ := Fintype.card D
      d'*charge (2/(Fintype.card M:ℝ)) (d'^3*(c/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
    ∃ (s : Finset I) (j : J s), s.card = 2 ∧ 0 < L s j ∧
      Spread M (p s) (V s j) c f ρ τ μ := by
  by_cases big : ∃ (s : Finset I) (j : J s), s.card = 2 ∧ 0 < L s j ∧
      Spread M (p s) (V s j) c f ρ τ μ
  · exact .inr big
  have two : ∀ t, t.card = 2 → 4 * (∑ j, mass (clip q (X t) j)) ≤ g := by
    intro t w
    rw [h.two t w]
    rcases second_level (h.mask t w) w hq hu hc hf hρ hτ spare pad h.cap2 with i|⟨j,a',b'⟩
    · exact i
    · exact (big ⟨t,j,w,a',b'⟩).elim
  have ht : Tests M q T X Y a b d r e z g y :=
    ⟨h.split,h.lower_one,h.lower_two,h.one,two,h.cap,h.room1,h.room2⟩
  exact .inl (short_with_padding order (short_case ht hq n hd hr he ha hb) hq
    ((norm hq).trans n) (project hq hl h.pair) hl hg hy hm hρ hτ room n pad)

end Growth.SixChoice
end

/- From any preliminary rank approximation to an invariant candidate
   subspace of no larger dimension. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FitSpectrum
open Finset Join LinkRotation SpectralList SpectralWindow SpectralFactors
open VariableRank ScalarResidual
open BGT.Gap.Power.Rotations.Sketch (diag diag_self)
open scoped Classical
set_option maxHeartbeats 490000

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
  {X : A → B → ℝ} {L : A → ℝ} {V : A → A → ℝ} {U : K → A → ℝ}
  {b g r e : ℝ} {s : Finset A}

def weight (U : K → A → ℝ) (x : A → ℝ) := ∑ i, (∑ j, U i j * x j)^2

omit [DecidableEq K] in
theorem pos (U : K → A → ℝ) (x : A → ℝ) : 0 ≤ weight U x := by
  unfold weight
  positivity

theorem bessel (o : Ortho U) (x : A → ℝ) : weight U x ≤ ∑ j, x j ^ 2 := by
  simpa [weight,mass,proj] using projection_bound (fun a (_ : Unit) => x a) o

theorem sum_weight (h : Spec X L V) (o : Ortho U) :
    ∑ i, weight U (V i) = Fintype.card K := by
  unfold weight
  rw [sum_comm]
  have p (j : K) : ∑ i, (∑ a, U j a * V i a)^2 = 1 := by
    have m := FreezeList.energy (isometry h.cols) (U j)
    simp only [act,mul_comm (V _ _) _] at m
    rw [m]
    simpa only [sq,gram,diag_self] using o j j
  simp [p]

omit [DecidableEq K] in
theorem projection (h : Spec X L V) (U : K → A → ℝ) :
    mass (proj U X) = ∑ i, L i * weight U (V i) := by
  have a : gram X = gram (factor V L) :=
    funext fun x => funext fun y => (recover h x y).trans (formula h.nn V x y).symm
  rw [proj_eq,a,← proj_eq,mass,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [weight,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have p : proj U (factor V L) k i = Real.sqrt (L i) * ∑ a, U k a * V i a := by
    rw [proj,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold factor;ring
  rw [p,mul_pow,Real.sq_sqrt (h.nn _)]

theorem lost (h : Spec X L V) (o : Ortho U) (R : K → B → ℝ) :
    ∑ i, L i * (1-weight U (V i)) ≤ VariableRank.residual X U R := by
  have u := least X o R
  simp only [mul_sub,mul_one,sum_sub_distrib,total h,← projection h]
  exact sub_le_iff_le_add.mpr u

theorem missing (h : Spec X L V) (o : Ortho U) (w : Window L s b g)
    (hb : 0 ≤ b) (R : K → B → ℝ) :
    b * ((s.card:ℝ) - Fintype.card K) ≤ VariableRank.residual X U R := by
  have p (i : A) : 0 ≤ 1 - weight U (V i) :=
    sub_nonneg.mpr ((bessel o _).trans_eq (rows_unit h _))
  have q : ∑ i ∈ s, weight U (V i) ≤ (Fintype.card K:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _ _)).trans_eq (sum_weight h o)
  refine le_trans ?_ (lost h o R)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (h.nn i) (p i)))
  refine le_trans ?_ (sum_le_sum fun i k => mul_le_mul_of_nonneg_right (w.large i k) (p i))
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left q _) hb

theorem rank_first (h : Spec X L V) (w : Window L s b g)
    (hb : 0 < b) (a : Near X r e) (k : e < b) : (s.card:ℝ) ≤ r := by
  obtain ⟨m,U,R,c,o,p⟩ := a
  have z := (missing h o w hb.le R).trans_lt (p.trans_lt k)
  rw [Fintype.card_fin] at z
  have u : s.card ≤ m := by
    by_contra! q
    have q' : (m:ℝ)+1 ≤ s.card := by exact_mod_cast Nat.succ_le_of_lt q
    exact z.not_ge (le_mul_of_one_le_right hb.le (by linarith))
  exact (Nat.cast_le.mpr u).trans c

def list (V : A → A → ℝ) (s : Finset A) (j : s) := V j.val

theorem rows (h : Spec X L V) (s : Finset A) : Ortho (list V s) := by
  intro i j
  have q := h.rows i.val j.val
  simpa only [list,gram,SpectralList.swap,BGT.Gap.Power.Rotations.Sketch.diag,Subtype.val_inj] using q

theorem indicator (h : Spec X L V) (s : Finset A) (i : A) :
    weight (list V s) (V i) = if i ∈ s then 1 else 0 := by
  have k (j : s) : ∑ a, list V s j a * V i a = if j.val = i then 1 else 0 :=
    h.rows _ _
  unfold weight
  simp_rw [k]
  by_cases z : i ∈ s
  · rw [sum_eq_single (⟨i,z⟩ : s)]
    · simp [z]
    · intro j _ p
      have n : j.val ≠ i := fun e => p (Subtype.ext e)
      simp [n]
    · simp
  · have n (j : s) : j.val ≠ i := fun e => z (e ▸ j.property)
    simp [n,z]

theorem tail (h : Spec X L V) (s : Finset A) :
    VariableRank.residual X (list V s) (proj (list V s) X) = ∑ i, low L s i := by
  rw [exact_residual X (rows h s),projection h,← total h,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases u : i ∈ s <;> simp [indicator h,low,u]

theorem approximate (h : Spec X L V) (w : Window L s b g) (hb : 0 < b)
    (hg : 0 < g) (a : (s.card:ℝ) ≤ r) :
    Near X r ((Fintype.card A:ℝ)*(b+(Fintype.card A:ℝ)*g)) := by
  refine ScalarResidual.replace (list V s) (proj (list V s) X) r
    (by simpa using a) ?_
  rw [tail h,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun _ _ => (levels w hb hg).2 _

open SpectralMotion FreezeHigh

variable {J : Type} {l : Finset J} {W : J → A → A → ℝ} {Z : J → B → B → ℝ}
  {δ u : ℝ} {p : A → ℝ}

def Limit (W : J → A → A → ℝ) (l : Finset J) (p : A → ℝ) (η r : ℝ) :=
  ∀ V, SlotAction.Dot V → SlotAction.Dot (SpectralList.swap V) →
    ∀ s : Finset A, 2*s.card ≤ Fintype.card A →
    (∀ i ∈ s, ∀ a, p a = 0 → V i a = 0) →
    (∀ j ∈ l, Stable V s (W j) η) → (s.card:ℝ) ≤ r

theorem improve (f : Family X l W Z δ) (zero : ∀ i, p i = 0 → ∀ j, X i j = 0)
    (a : Near X u e) (size : 2*u ≤ Fintype.card A)
    (hb : 0 < b) (k : e < b) (hg : 0 < g)
    (cap : Limit W l p (2*|δ|/g) r) :
    Near X r ((Fintype.card A:ℝ)*(b+(Fintype.card A:ℝ)*g)) := by
  obtain ⟨L,V,h⟩ := SpectralList.spectrum X
  obtain ⟨s,w⟩ := exists_window L b hg
  have q := rank_first h w hb a k
  have m : 2*s.card ≤ Fintype.card A := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans size)
  refine approximate h w hb hg (cap V h.cols h.rows s m ?_ (all_stable f h w hg))
  exact fun i z a y => SpectralFactors.zero h (hb.trans_le (w.large i z)).ne' (zero a y)

end Growth.FitSpectrum
end

/- Shrinking a preliminary rank approximation to a matrix after
   subtracting its scalar part. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CoarseFit
open Finset Join LinkRotation VariableRank ScalarResidual FreezeHigh FitSpectrum
open scoped Classical
set_option maxHeartbeats 400000

variable {A B J : Type} [Fintype A] [Fintype B] {X Y : A → B → ℝ}
  {u d s r e b g a δ κ : ℝ} {l : Finset J} {p : A → ℝ}
  {W : J → A → A → ℝ} {Z : J → B → B → ℝ}

def sub (X Y : A → B → ℝ) (i : A) (j : B) := X i j - Y i j
def times (t : ℝ) (X : A → B → ℝ) (i : A) (j : B) := t * X i j

theorem twice (X Y : A → B → ℝ) : mass (sub X Y) ≤ 2*mass X + 2*mass Y := by
  simp only [mass,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    unfold sub
    nlinarith only [sq_nonneg (X i j + Y i j)]

theorem magnitude (h : Near (sub X Y) u κ) (small : u*d⁻¹ ≤ 1/16)
    (hκ : κ ≤ 1) (one : mass X ≤ 1) (hd : 0 < d)
    (c : Cut Y (d⁻¹*s)) (hs : 0 ≤ s) (hy : s/2 ≤ mass Y) :
    mass (sub X Y) ≤ 16 := by
  obtain ⟨k,V,R,hk,o,w⟩ := h
  have a := least (sub X Y) o R
  have v : mass (proj V Y) ≤ s/16 := by
    have e := flat_projection o c (by positivity)
    rw [Fintype.card_fin,← mul_assoc] at e
    exact e.trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hk (by positivity)).trans (by simpa using small)) hs)
  have m : mass (proj V (sub X Y)) ≤ 2*mass X + 2*(s/16) := by
    unfold sub
    rw [project_sub]
    refine (twice _ _).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (projection_bound _ o) (by norm_num))
      (mul_le_mul_of_nonneg_left v (by norm_num))
  have q : mass Y ≤ 2*mass X + 2*mass (sub X Y) := by
    have z : sub X (sub X Y) = Y := funext fun i => funext fun j => sub_sub_cancel _ _
    simpa only [z] using twice X (sub X Y)
  linarith only [a,w,m,q,one,hκ,hy]

theorem rescale (t : ℝ) (X : A → B → ℝ) :
    mass (times t X) = t^2 * mass X := by simp only [mass,times,mul_pow,mul_sum]

theorem scale_near (h : Near X r e) (t : ℝ) : Near (times t X) r (t^2 * e) := by
  obtain ⟨k,V,R,hk,o,w⟩ := h
  refine ⟨k,V,times t R,hk,o,?_⟩
  have eq : approx V (times t R) = times t (approx V R) := by
    funext i j
    simp only [approx,times,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have z : sub (times t X) (times t (approx V R)) = times t (sub X (approx V R)) :=
    funext fun i => funext fun j => (mul_sub _ _ _).symm
  unfold VariableRank.residual
  rw [eq]
  change mass (sub _ _) ≤ _
  rw [z,rescale]
  exact mul_le_mul_of_nonneg_left w (sq_nonneg _)

theorem close (h : Near X r e) (a : e ≤ b) : Near X r b := by
  obtain ⟨k,V,R,hk,o,w⟩ := h
  exact ⟨k,V,R,hk,o,w.trans a⟩


def Fixed (X : A → B → ℝ) (l : Finset J) (W : J → A → A → ℝ)
    (Z : J → B → B → ℝ) (δ : ℝ) :=
  ∀ i ∈ l, mass (sub X (rotate (W i) (Z i) X)) ≤ δ^2

theorem scale_move (R : A → A → ℝ) (S : B → B → ℝ) (t : ℝ) :
    rotate R S (times t X) = times t (rotate R S X) := by
  funext i j
  simp only [rotate,row,act,times,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem difference (R : A → A → ℝ) (S : B → B → ℝ) :
    rotate R S (sub X Y) = sub (rotate R S X) (rotate R S Y) := by
  funext i j
  simp only [rotate,row,act,sub,mul_sub,sum_sub_distrib]

theorem family (h : Fixed X l W Z δ) (f : Fixed Y l W Z δ)
    (o : ∀ i ∈ l, Iso (W i)) (m : ∀ i ∈ l, Iso (Z i))
    (a : mass (sub X Y) ≤ 16) : Family (times (1/4) (sub X Y)) l W Z δ := by
  refine ⟨by rw [rescale];linarith,o,m,?_⟩
  intro i t
  let R := W i
  let S := Z i
  have eq :
      sub (times (1/4) (sub X Y)) (rotate R S (times (1/4) (sub X Y))) =
      times (1/4) (sub (sub X (rotate R S X)) (sub Y (rotate R S Y))) := by
    rw [scale_move,difference]
    funext x y
    simp only [sub,times]
    ring
  change mass (sub (times _ _) _) ≤ _
  rw [eq,rescale]
  have v := twice (sub X (rotate R S X)) (sub Y (rotate R S Y))
  have p : mass (sub X (rotate R S X)) ≤ δ^2 := h i t
  have z : mass (sub Y (rotate R S Y)) ≤ δ^2 := f i t
  linarith only [v,p,z,sq_nonneg δ]

def Initial {n : ℕ} (H : Fin n → A → B → ℝ) (X : A → B → ℝ) (p : A → ℝ)
    (l : Finset J) (W : J → A → A → ℝ) (Z : J → B → B → ℝ) (δ d r u κ : ℝ) :=
  ∃ (Y : A → B → ℝ) (s : ℝ) (c : Fin n → ℝ), 0 ≤ s ∧
    Cut Y (d⁻¹*s) ∧ (1/2+r*d⁻¹)*s ≤ mass Y ∧
    (∑ i, c i ^ 2) ≤ s ∧ dot X Y = ∑ i, dot X (H i) * c i ∧
    (∀ i, p i = 0 → ∀ j, Y i j = 0) ∧ Fixed Y l W Z δ ∧ Near (sub X Y) u κ

theorem refine_rank {n : ℕ} {H : Fin n → A → B → ℝ}
    (big : a ≤ mass X)
    (zero : ∀ i, p i = 0 → ∀ j, X i j = 0)
    (f : Family X l W Z δ) (h : Initial H X p l W Z δ d r u κ)
    (sz : 2*u ≤ Fintype.card A) (small : u*d⁻¹ ≤ 1/16)
    (hd : 0 < d) (hr : 0 ≤ r) (hκ : κ ≤ 1)
    (hb : 0 < b) (k : (1/4:ℝ)^2*κ < b) (hg : 0 < g)
    (cap : Limit W l p (2*|δ|/g) r) (he : 0 ≤ e)
    (loss : 16*((Fintype.card A:ℝ)*(b+(Fintype.card A:ℝ)*g)) ≤ e*a) :
    PairInput.ScalarFit H X d r e := by
  obtain ⟨Y,s,c,hs,y,z,w,v,j,m,h⟩ := h
  refine ⟨Y,s,c,hs,y,z,w,v,?_⟩
  have q : s/2 ≤ mass Y := by nlinarith only [z,show 0 ≤ r*d⁻¹*s by positivity]
  have n₀ := magnitude h small hκ f.unit hd y hs q
  have t := family (show Fixed X l W Z δ from f.moved) m f.first f.second n₀
  have zero' : ∀ i, p i = 0 → ∀ v, times (1/4) (sub X Y) i v = 0 := by
    intro i hi v
    simp [times,sub,zero i hi,j i hi]
  have top := improve t zero' (scale_near h _) sz hb k hg cap
  have m' := scale_near top 4
  have eq : times 4 (times (1/4) (sub X Y)) = sub X Y := by
    funext i x
    unfold times
    ring
  rw [eq] at m'
  exact close m' (by norm_num only [show (4:ℝ)^2 = 16 by norm_num]
                     exact loss.trans (mul_le_mul_of_nonneg_left big he))


theorem zero_fit {n : ℕ} (H : Fin n → A → B → ℝ) (z : mass X = 0) (hr : 0 ≤ r) :
    PairInput.ScalarFit H X d r e := by
  refine ⟨fun _ _ => 0,0,fun _ => 0,le_rfl,?_,?_,?_,?_,?_⟩
  · intro x
    simp
  · simp [mass]
  · simp
  · simp [dot]
  · apply ScalarResidual.replace (fun (_ : Fin 0) (_ : A) => 0) (fun _ _ => 0) _ (by simpa using hr)
    simp [VariableRank.residual,approx,z]

open RepeatedInput SlotAction CutSlots Doubling CellAction ThresholdCell

variable {D Ω I : Type} [Fintype Ω] [inst : DecidableEq Ω] [Fintype D] [Fintype I] [DecidableEq I]
    {T : (Option Ω → D) → ℝ} {R : D → D → ℝ}

def frame (Ω D : Type) := (Equiv.prodComm D (Ω → D)).trans (extra Ω D)

theorem size (T : (Option Ω → D) → ℝ) : mass (view T) = normSq T :=
  CutSlots.measure T (frame Ω D)

theorem move (h : Shift R T δ) :
    mass (sub (view T) (rotate R (box Ω R) (view T))) ≤ δ^2 := by
  have eq := Subsingleton.elim inst (show DecidableEq Ω from fun i j => Classical.propDecidable (i = j))
  rw [eq]
  let : DecidableEq Ω := fun i j => Classical.propDecidable (i = j)
  let : DecidableEq (Option Ω) := fun i j => Classical.propDecidable (i = j)
  have v (i : D) (j : Ω → D) (k : D) (l : Ω → D) :
      box (Option Ω) R (frame Ω D (i,j)) (frame Ω D (k,l)) = R i k * box Ω R j l :=
    (box_more R j l i k).trans (mul_comm _ _)
  have a := SlotAction.factor R (box Ω R) (box (Option Ω) R) (frame Ω D) v T
  rw [Shift,← measure _ (frame Ω D)] at h
  refine le_trans (Eq.le ?_) h
  exact congrArg mass (funext fun i => funext fun j =>
    congrArg (fun t => view T i j - t) (a i j).symm)

def parallel (Ω : Type) [Fintype Ω] (U : J → D → D → ℝ) (i : J) := box Ω (U i)

theorem on_list {U : J → D → D → ℝ}
    (n : normSq T ≤ 1) (o : ∀ i ∈ l, Dot (U i))
    (m : ∀ i ∈ l, Shift (U i) T a) (h : a^2 ≤ δ^2) :
    Family (view T) l U (parallel Ω U) δ :=
  ⟨(size T).le.trans n,fun i x => SpectralList.isometry (o i x),
   fun i x => SlotSpectrum.box_iso _ (o i x),fun i x => (move (m i x)).trans h⟩


variable {p' : D → ℝ} {m n : ℕ} {W' : J → D → D → ℝ} {U : J × J → D → D → ℝ}
  {s' : Finset I} {H : Fin m → D → (s' → D) → ℝ} {η : ℝ}

def Preliminary (s : Finset I) (p : D → ℝ) (W : J → D → D → ℝ)
    (U : J × J → D → D → ℝ) (l : Finset J)
    (H : Fin m → D → (s → D) → ℝ) (n : ℕ) (a η δ d r u κ : ℝ) :=
  ∀ t, Allow l t n a 1 → ∀ X : SlotSpectrum.FrontRow s D → ℝ,
    Support p X → normSq X ≤ 1 → a ≤ normSq X → Steady W t X η →
    Initial H (view X) p (t ×ˢ t) U (parallel s U) δ d r u κ

omit [Fintype I] in
theorem fits (h : Preliminary s' p' W' U l H n a η δ d r u κ)
    (o : ∀ i ∈ l, Dot (W' i)) (v : Pairs W' l U) (hz : η^2 ≤ δ^2)
    (sz : 2*u ≤ Fintype.card D) (small : u*d⁻¹ ≤ 1/16)
    (hd : 0 < d) (hr : 0 ≤ r) (hκ : κ ≤ 1)
    (hb : 0 < b) (k : (1/4:ℝ)^2 * κ < b) (hg : 0 < g)
    (cap : ∀ t, Allow l t n a 1 → Limit U (t ×ˢ t) p' (2*|δ|/g) r) (he : 0 ≤ e)
    (loss : 16*((Fintype.card D:ℝ)*(b+(Fintype.card D:ℝ)*g)) ≤ e*a) :
    Fits s' p' W' l H n a η d r e := by
  rintro t y X w q (z|z) x
  · exact zero_fit H ((size X).trans z) hr
  have sub : t ⊆ l := y.choose_spec.2.1
  have move' := on_list (Ω:=s') (T:=X) q (dots o v sub) (shifts v sub x) hz
  have supp : ∀ i, p' i = 0 → ∀ j, view X i j = 0 :=
    fun i l j => w (extra s' D (j,i)) l
  exact refine_rank (z.trans_eq (size X).symm) supp move' (h t y X w q z x)
    sz small hd hr hκ hb k hg (cap t y) he loss

end Growth.CoarseFit
end

/- Actual spectral cuts for all nonempty input sets. The two
   spectral levels need no common choice of a freezing cell.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MovingChoice
open Finset Join CutSlots SlotAction SamplingExpansion DirectSumList
open SpectralList SpectralWindow SpectralFactors
open RepeatedInput TraceSelection BeforeMask SlotSpectrum CellAction
open Doubling ChangeFrame
open ThresholdCell AdaptedMask ShortRemainders ProperCuts
open scoped Classical
set_option maxHeartbeats 560000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J}
  {δ z d r e a v c f y : ℝ} {q p : D → ℝ} {n m : ℕ}
  {W : J → D → D → ℝ} {U : J × J → D → D → ℝ}
  {b g : Finset I → ℝ}

structure Choice (T : (Option I → D) → ℝ) (s : Finset I) (b g : ℝ) where
  L : FrontRow s D → ℝ
  V : FrontRow s D → FrontRow s D → ℝ
  F : Finset (FrontRow s D)
  spec : Spec (CutOrder.initial T s) L V
  window : Window L F b g

abbrev Choices (T : (Option I → D) → ℝ) (b g : Finset I → ℝ) :=
  ∀ s, Choice T s (b s) (g s)

def select (T : (Option I → D) → ℝ) (b g : Finset I → ℝ)
    (hg : ∀ s, 0 < g s) : Choices T b g :=
  fun s => Classical.choice (show Nonempty (Choice T s (b s) (g s)) from by
    obtain ⟨L,V,h⟩ := spectrum (CutOrder.initial T s)
    obtain ⟨F,w⟩ := exists_window L (b s) (hg s)
    exact ⟨L,V,F,h,w⟩)

def front (C : Choices T b g) : MixedCost.Factors D D (fun s : Finset I => FrontRow s D) :=
  fun s => family (high (C s).L (C s).F) (C s).V

def back (C : Choices T b g) : MixedCost.Factors D D (fun s : Finset I => FrontRow s D) :=
  fun s => family (low (C s).L (C s).F) (C s).V

theorem split (C : Choices T b g) (s : Finset I) :
    SplitAt T s (front C s) (back C s) :=
  high_low (C s).spec (C s).F

theorem lower (C : Choices T b g) (hb : 0 < b s) (hg : 0 < g s)
    (price : b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ a) :
    Cut (columns (back C s)) a :=
  cut_mono (SlotSpectrum.lower (C s).spec (C s).window hb hg) price

theorem first (C : Choices T b g) (t : normSq T ≤ 1) (a : Support p T)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : 0 < b s) (hg : 0 < g s)
    {H : Fin m → D → (s → D) → ℝ}
    (fit : Fits s p W l H n (b s) (ThresholdCell.error s D n δ (g s)) d r e)
    (h : ∀ i, mass (H i) ≤ 1) (hd : 0 < d) (hz : 0 ≤ z)
    (v : Cut (array T s) z) (x : CutOrder.left T s q (4/d))
    (y : CutOrder.right T s q (4/d)) :
    TraceTest q s (front C s) d r e ((m:ℝ)*z) :=
  ThresholdCell.first t a o u (C s).spec (C s).window hn hb hg fit h hd hz v x y

variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M]
  [Nonempty D] [DecidableEq D] {ρ τ μ ζ : ℝ}

def Escape (M : Type) [Fintype M] (s : Finset I)
    (U : J × J → D → D → ℝ) (l : Finset J) (n : ℕ) (b δ ζ a f ρ τ μ : ℝ) :=
  ∃ t : Finset J, ∃ (Q : D → D → ℝ) (B : J × J → D → D → ℝ)
      (X : (Option (Fin 5) → D) → ℝ),
    Allow l t n b 2 ∧ Dot Q ∧ normSq X = 1 ∧
    All X ((Fintype.card D:ℝ)^3*(a/f)^4) ∧
    (∀ i ∈ t ×ˢ t, Dot (B i) ∧ Conj Q (U i) (B i) ∧
      Shift (B i) X (4*(Fintype.card D)*Real.sqrt (MovingMask.cost (Option s) D δ ζ/f))) ∧
    ∀ q, Block q → Good M X q μ ρ τ

theorem second (C : Choices T b g) (t : normSq T ≤ 1) (hq : Block q)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : 0 < b s) (hg : 0 < g s) (k : s.card = 2)
    (before : Rows q (CutOrder.initial T s) a)
    (rel : Pairs W l U) (eq : d = Fintype.card D) (hc : 0 ≤ c) (h : c ≤ 1/d)
    (cap : Narrow q U l n (b s) (ThresholdCell.error s D n δ (g s)) d c v ζ) (hζ : 0 ≤ ζ)
    (ha : 0 ≤ a) (hf : 0 < f) (hr : 0 < ρ) (ht : 0 < τ)
    (room : let d' : ℝ := Fintype.card D
      d'*charge (2/(Fintype.card M:ℝ)) (d'^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) (hy : 4*(f+3*(v*a)) ≤ y) :
    4*(∑ j, mass (clip q (front C s) j)) ≤ y ∨
      Escape M s U l n (b s) (ThresholdCell.error s D n δ (g s)) ζ (4/d) f ρ τ μ := by
  have hd : 0 < d := by rw [eq];positivity
  obtain ⟨t',p,Q,B,k',adm,cc,mask,w⟩ := obtain_mask t o u (C s).spec (C s).window hn hb hg
    before rel eq hc h cap
  rcases second_level mask k hq ha (by positivity) hf hr ht room pad hy with v|⟨j,q',z⟩
  · left
    rw [as_trace _ mask.weights,preserved hq adm] at v
    change 4*(∑ j, mass (clip q (family (high (C s).L (C s).F) (C s).V) j)) ≤ y
    rwa [as_trace _ mask.weights]
  obtain ⟨X,norm,a',turn',good⟩ := z
  right
  refine ⟨t',Q,B,X,k',adm.1,norm,a',?_,good⟩
  intro i hi
  obtain ⟨d,c,l⟩ := cc i hi
  exact ⟨d,c,turn' _ _ _ d l hζ (w j q' _ hi)⟩



variable {b₁ b₂ Y : ℝ} {H : ∀ s : Finset I, Fin m → D → (s → D) → ℝ}

theorem six (order : Fintype.card I = 5) (t : normSq T ≤ 1) (hq : Block q)
    (support : Support p T) (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : ∀ s, 0 < b s) (hg : ∀ s, 0 < g s)
    (low1 : ∀ s : Finset I, s.card = 1 → b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ b₁)
    (low2 : ∀ s : Finset I, s.card = 2 → b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ b₂)
    (fit : ∀ s : Finset I, s.card = 1 → Fits s p W l (H s) n (b s) (ThresholdCell.error s D n δ (g s)) d r e)
    (axes : ∀ s : Finset I, s.card = 1 → ∀ i, mass (H s i) ≤ 1)
    (x : ∀ s : Finset I, s.card = 1 → CutOrder.left T s q (4/d))
    (y' : ∀ s : Finset I, s.card = 1 → CutOrder.right T s q (4/d))
    (pairs : Sizes T 2 z)
    (before : ∀ s : Finset I, s.card = 2 → Rows q (CutOrder.initial T s) a)
    (rel : Pairs W l U) (eq : d = Fintype.card D) (hc : 0 ≤ c) (h : c ≤ 1/d)
    (cap : ∀ s : Finset I, s.card = 2 → Narrow q U l n (b s) (ThresholdCell.error s D n δ (g s)) d c v ζ) (hζ : 0 ≤ ζ)
    (ha : 0 ≤ a) (hf : 0 < f) (hr : 0 ≤ r) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (term1 : 2*(2*e+20*r/d+8*((m:ℝ)*z)) ≤ y)
    (term2 : 4*(f+3*(v*a)) ≤ y)
    (price1 : w M * b₁ ≤ Y) (price2 : w M ^ 2 * b₂ ≤ Y)
    (hm : w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : ShortRemainders.cost M D y z Y ≤ ρ)
    (spare : let d' : ℝ := Fintype.card D
      d'*charge (2/(Fintype.card M:ℝ)) (d'^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ s : Finset I, s.card = 2 ∧
        Escape M s U l n (b s) (ThresholdCell.error s D n δ (g s)) ζ (4/d) f ρ τ μ := by
  let C := select T b g hg
  have hd : 0 < d := by rw [eq];positivity
  by_cases z' : ∃ s : Finset I, s.card = 2 ∧
      Escape M s U l n (b s) (ThresholdCell.error s D n δ (g s)) ζ (4/d) f ρ τ μ
  · exact .inr z'
  have one (s : Finset I) (k : s.card = 1) : TraceTest q s (front C s) d r e ((m:ℝ)*z) := by
    have h : Holds T (slots s) z := pairs (slots s) (by rw [counted,k])
    have ss := right_split (separated (D:=D) s)
    have c₀ := CutSlots.read (X:=T) ss h
    have cut : Cut (array T s) z := c₀
    exact first (s:=s) C t support o u hn (hb _) (hg _) (fit s k) (axes s k) hd hz cut (x s k) (y' s k)
  have two (s : Finset I) (k : s.card = 2) : 4*(∑ j, mass (clip q (front C s) j)) ≤ y := by
    rcases second (s:=s) C t hq o u hn (hb _) (hg _) k (before s k) rel eq hc h (cap s k) hζ
      ha hf hρ hτ spare pad term2 with k'|k'
    · exact k'
    · exact (z' ⟨s,k,k'⟩).elim
  have cert : Tests M q T (front C) (back C) b₁ b₂ d r e ((m:ℝ)*z) y Y :=
    ⟨fun s _ _ => split C s,fun s k => lower C (hb _) (hg _) (low1 s k),
      fun s k => lower C (hb _) (hg _) (low2 s k),one,two,term1,price1,price2⟩
  exact .inl (short_with_padding order (short_case cert hq t hd hr he h₁ h₂) hq
    ((SixChoice.norm hq).trans t) (SixChoice.project hq hz pairs) hz hy hY hm hρ hτ budget t pad)

end Growth.MovingChoice
end

/- Control the diagonal marginals in every adapted frame, using
   only singleton bounds on the original tensor. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarginalRows
open Finset Join LinkRotation CutSlots SlotAction SlotFilter RepeatedInput
open ChangeFrame DirectSumList SamplingExpansion
open scoped Classical
set_option maxHeartbeats 380000

variable {Ω D K : Type} [Fintype D] [Fintype Ω] [Fintype K]
  {a : ℝ} {q : D → ℝ} {Q : D → D → ℝ} {T : (Ω → D) → K → ℝ}

abbrev Rest (i : Ω) (D : Type) := CaptureSlot.Other i → D

def single (q : D → ℝ) (T : (Ω → D) → K → ℝ) (i : Ω)
    (x : D) (z : Rest i D × K) := q x * T (CaptureSlot.split i D (x,z.1)) z.2

theorem norm_le (h : Dot Q) (c : D) : ∑ x, Q c x ^ 2 ≤ 1 := by
  have f : Cut Q 1 := fun u => by
    rw [one_mul];exact (FreezeList.energy (SpectralList.isometry h) u).le
  have z := Join.reverse f zero_le_one (fun j => if j = c then 1 else 0)
  simpa using z

theorem transposed (h : Admits q Q) {c : D} (k : q c = 1) (x : D) :
    q x * Q c x = Q c x := by
  by_cases y : q x = q c
  · rw [y,k,one_mul]
  have z := abs_nonpos_iff.mp (h.2 c x (Ne.symm y))
  rw [z,mul_zero]

def test (q : D → ℝ) (T : (Ω → D) → K → ℝ) (i : Ω)
    (f : D → ℝ) (z : K) (x : Rest i D) := ∑ y, single q T i y (x,z) * f y

omit [Fintype K] in
theorem expand (h : Admits q Q) {c : D} (k : q c = 1) (T : (Ω → D) → K → ℝ)
    (i : Ω) (x : Rest i D) (z : K) :
    transform (box Ω Q) T (CaptureSlot.split i D (c,x)) z =
      act (box (CaptureSlot.Other i) Q) (test q T i (Q c) z) x := by
  unfold transform LinkRotation.row act
  rw [← Equiv.sum_comp (CaptureSlot.split i D),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [test,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [CaptureSlot.box_coord,single]
  linear_combination -box (CaptureSlot.Other i) Q x y * T (CaptureSlot.split i D (j,y)) z *
    (transposed h k j)

theorem select (f : (Ω → D) → ℝ) (i : Ω) (c : D) :
    (∑ x : Ω → D, if x i = c then f x else 0) =
      ∑ y : Rest i D, f (CaptureSlot.split i D (c,y)) := by
  rw [← Equiv.sum_comp (CaptureSlot.split i D),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [CaptureSlot.first]

theorem aggregate {E : Type} [Fintype E] (f : E → K → ℝ) (p : E × K → ℝ)
    (z : ∀ k, (∑ x, f x k * f x k) = ∑ x, p (x,k)^2) :
    (∑ x, gram f x x) = ∑ y, p y ^2 := by
  simp only [gram,Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => z k

omit [Fintype K] in
theorem energy (h : Admits q Q) {c : D} (k : q c = 1)
    (T : (Ω → D) → K → ℝ) (i : Ω) (z : K) :
    let f (x : Rest i D) := transform (box Ω Q) T (CaptureSlot.split i D (c,x)) z
    (∑ x, f x * f x) = ∑ x, (test q T i (Q c) z x)^2 := by
  dsimp only
  simp_rw [expand h k]
  have u := SlotSpectrum.box_iso (CaptureSlot.Other i) h.1
  simp only [sq]
  exact u _ _

theorem on_row (h : Admits q Q) {c : D} (k : q c = 1)
    (T : (Ω → D) → K → ℝ) (i : Ω) :
    (∑ x : Ω → D, if x i = c then gram (transform (box Ω Q) T) x x else 0) =
      ∑ z : Rest i D × K, (∑ j, single q T i j z * Q c j)^2 := by
  rw [select (fun x => gram (transform (box Ω Q) T) x x) i c]
  exact aggregate (fun x => transform (box Ω Q) T (CaptureSlot.split i D (c,x)))
    (fun y : Rest i D × K => test q T i (Q c) y.2 y.1) (energy h k T i)

theorem rows (ha : 0 ≤ a) (s : ∀ i, Cut (single q T i) a) : Rows q T a := by
  intro Q h i c k
  rw [on_row h k T i]
  exact (Join.reverse (s i) ha (Q c)).trans (mul_le_of_le_one_right ha (norm_le h.1 c))


variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
  {X : (Option I → D) → ℝ}

def project (s : Finset I) (i : Option s) := i.map (fun j => j.val)
def core (s : Finset I) (D : Type) (i : Option s) :
    D × (Rest i D × Back s D) ≃ (Option I → D) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr
    (CaptureSlot.split i D) (Equiv.refl _)).trans (SlotSpectrum.split s D))

omit [Fintype I] [Fintype D] in
theorem here (s : Finset I) (x : Option s → D) (y : Back s D) (j : Option s) :
    SlotSpectrum.split s D (x,y) (project s j) = x j := by
  obtain ⟨⟨x,c⟩,rfl⟩ := (Doubling.extra s D).surjective x
  have f : SlotSpectrum.split s D (Doubling.extra s D (x,c),y) =
      Doubling.extra I D (merge s D (x,y),c) := by
    unfold SlotSpectrum.split
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
    rfl
  rw [f]
  cases j with
  | none => rfl
  | some j =>
    change merge s D (x,y) j.val = x j
    simp [merge,j.property]

omit [Fintype I] [Fintype D] in
theorem there (s : Finset I) (x : Option s → D) (y : Back s D) {j : I}
    (h : j ∉ s) : SlotSpectrum.split s D (x,y) (some j) = y ⟨j,h⟩ := by
  obtain ⟨⟨x,c⟩,rfl⟩ := (Doubling.extra s D).surjective x
  have f : SlotSpectrum.split s D (Doubling.extra s D (x,c),y) =
      Doubling.extra I D (merge s D (x,y),c) := by
    unfold SlotSpectrum.split
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
    rfl
  rw [f]
  change merge s D (x,y) j = y ⟨j,h⟩
  simp [merge,h]

omit [Fintype I] [Fintype D] in
theorem at_core (s : Finset I) (i : Option s) (x : D) (y : Rest i D × Back s D) :
    core s D i (x,y) (project s i) = x :=
  (here s _ _ i).trans (CaptureSlot.first i x y.1)

omit [Fintype I] [Fintype D] in
theorem separates (s : Finset I) (i : Option s) :
    Split (fun j => j = project s i) (core s D i) := by
  constructor
  · rintro _ rfl x y z
    rw [at_core,at_core]
  intro j n x a y
  have f (k : Option s) (t : project s k = j) :
      core s D i (x,y) j = core s D i (a,y) j := by
    have w : k ≠ i := by rintro rfl;exact n t.symm
    rw [← t]
    exact (here s _ _ k).trans ((CaptureSlot.rest i x y.1 ⟨k,w⟩).trans
      ((CaptureSlot.rest i a y.1 ⟨k,w⟩).symm.trans (here s _ _ k).symm))
  cases j with
  | none => exact f none rfl
  | some j =>
    by_cases b : j ∈ s
    · exact f (some ⟨j,b⟩) rfl
    exact (there s _ _ b).trans (there s _ _ b).symm

theorem adjust {P : Type} {a₁ a₂ : Fintype P}
    {U V : D → P → ℝ} (eq : ∀ i j, U i j = V i j)
    (h : @Cut D P _ a₁ U a) : @Cut D P _ a₂ V a := by
  have e : U = V := funext fun i => funext (eq i)
  subst V
  rwa [Subsingleton.elim a₂ a₁]

theorem of_tensor [Nonempty D] (ha : 0 ≤ a)
    (h : ∀ i, Holds (one q i X) (fun j => j = i) a) (s : Finset I) :
    Rows q (CutOrder.initial X s) a := by
  refine rows ha ?_
  intro i
  have p := CutSlots.read (separates (D:=D) s i) (h (project s i))
  simp only [one,at_core] at p
  refine adjust ?_ p
  intros
  rfl


open Doubling BeforeMask

def outputSplit (s : Finset I) (D : Type) :
    D × (Back s D × (s → D)) ≃ (Option I → D) :=
  (Equiv.prodCongr (Equiv.refl D) ((Equiv.prodComm _ _).trans (merge s D))).trans
    ((Equiv.prodComm _ _).trans (extra I D))

omit [Fintype I] [Fintype D] in
theorem out_sep (s : Finset I) : Split (fun i => i = none) (outputSplit s D) := by
  constructor
  · rintro _ rfl _ _ _
    rfl
  · rintro (_|i) t _ _ _
    · exact (t rfl).elim
    · rfl

theorem restrict {A B : Type} [Fintype A] [Fintype B] {Z : A → B → ℝ}
    (h : Cut Z a) (ha : 0 ≤ a) {p : B → ℝ} (u : Block p) :
    Cut (fun x y => p y * Z x y) a := by
  intro x
  have r : (∑ i, (p i * x i)^2) ≤ ∑ i, (x i)^2 := by
    refine sum_le_sum fun i _ => ?_
    rcases u i with z|z <;> simp [z,sq_nonneg]
  refine le_trans ?_ ((h (fun i => p i * x i)).trans (mul_le_mul_of_nonneg_left r ha))
  exact le_of_eq (sum_congr rfl fun i _ => congrArg (·^2) (sum_congr rfl fun j _ => by ring))

theorem left_cut [Nonempty D] (hq : Block q) (ha : 0 ≤ a)
    (h : Holds (one q none X) (fun j => j = none) a) (s : Finset I) :
    CutOrder.left X s q a := by
  have v := CutSlots.read (out_sep (D:=D) s) h
  have p : Block (fun x : Back s D × (s → D) => allIn q s x.2) :=
    fun x => kept hq x.2
  have c := restrict v ha p
  have eq : (fun i x => allIn q s x.2 * one q none X (outputSplit s D (i,x))) =
      GramOrder.flatten (fun i x => (x,i)) (fun i x => q i * allIn q s x) (array X s) := by
    funext i x
    change allIn q s x.2 * (q i * array X s (x.2,i) x.1) =
      q i * allIn q s x.2 * array X s (x.2,i) x.1
    ring
  rw [eq] at c
  exact c

omit [Fintype I] [Fintype D] in
theorem in_sep {i : s} (v : ∀ j : s, j = i) :
    Split (fun j => j = some i.val) (Doubling.left (merge s D)) := by
  have e : (fun j => j = some i.val) = inc False (fun j => j ∈ s) := by
    funext j
    apply propext
    cases j with
    | none => simp [inc]
    | some j =>
      simp only [inc,Option.some.injEq]
      exact ⟨fun z => z.symm ▸ i.property,fun z => congrArg Subtype.val (v ⟨j,z⟩)⟩
  rw [e]
  exact left_split (separated s)

theorem right_cut [Nonempty D] (hq : Block q) (ha : 0 ≤ a)
    (h : ∀ i, Holds (one q i X) (fun j => j = i) a) (v : s.card = 1) :
    CutOrder.right X s q a := by
  have t : Fintype.card s = 1 := by simpa using v
  obtain ⟨i,k⟩ := Fintype.card_eq_one_iff.mp t
  have w := CutSlots.read (in_sep (D:=D) k) (h (some i.val))
  have p : Block (fun x : Back s D × D => q x.2) := fun x => hq _
  have c := restrict w ha p
  have e (x : s → D) : allIn q s x = q (x i) := by
    rw [allIn,prod_eq_single i]
    · intro j _ z
      exact (z (k j)).elim
    · simp
  have b (x : s → D) (y : Back s D × D) :
      Doubling.left (merge s D) (x,y) (some i.val) = x i := by
    change merge s D (x,y.1) i.val = x i
    simp [merge,i.property]
  have eq : (fun x (y : Back s D × D) => q y.2 *
      one q (some i.val) X (Doubling.left (merge s D) (x,y))) =
      GramOrder.flatten (fun x i => (x,i)) (fun x i => q i * allIn q s x) (array X s) := by
    funext x y
    rw [one,b,GramOrder.flatten,e,← mul_assoc]
    rfl
  rw [eq] at c
  exact c

end Growth.MarginalRows
end

/- From simultaneous capture and a coarse approximation on the
   relative letters to the two alternative sampling conclusions.
   The initial tensor is not assumed harmonic. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LocalSix
open Finset Join CutSlots SlotAction SamplingExpansion DirectSumList
open Doubling SlotSpectrum CellAction BeforeMask ThresholdCell AdaptedMask
open ShortRemainders ProperCuts CoarseFit FitSpectrum SingleCapture
open MarginalRows MovingChoice
open scoped Classical
set_option maxHeartbeats 425000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J}
  {δ z d r e v c f y : ℝ} {q p : D → ℝ} {n m : ℕ}
  {W : J → D → D → ℝ} {U : J × J → D → D → ℝ}
  {b g : Finset I → ℝ}

def First (s : Finset I) (p : D → ℝ) (W : J → D → D → ℝ) (U : J × J → D → D → ℝ)
    (l : Finset J) (H : Fin m → D → (s → D) → ℝ) (n : ℕ)
    (a η d r e : ℝ) :=
  ∃ δ u κ b g : ℝ, Preliminary s p W U l H n a η δ d r u κ ∧
    η^2 ≤ δ^2 ∧ 2*u ≤ Fintype.card D ∧ u*d⁻¹ ≤ 1/16 ∧
    κ ≤ 1 ∧ 0 < b ∧ (1/4:ℝ)^2 * κ < b ∧ 0 < g ∧
    (∀ t, Allow l t n a 1 → Limit U (t ×ˢ t) p (2*|δ|/g) r) ∧
    16*((Fintype.card D:ℝ)*(b+(Fintype.card D:ℝ)*g)) ≤ e*a

omit [Fintype I] in
theorem first {a η : ℝ} {H : Fin m → D → (s → D) → ℝ}
    (h : First s p W U l H n a η d r e) (o : ∀ i ∈ l, Dot (W i))
    (v : Pairs W l U) (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e) :
    Fits s p W l H n a η d r e := by
  obtain ⟨_,_,_,_,_,w,x,y,z,κ,hb,k,hg,cap,loss⟩ := h
  exact fits w o v x y z hd hr κ hb k hg cap he loss

variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M]
  [Nonempty D] [DecidableEq D] {ρ τ μ ζ : ℝ}
variable {b₁ b₂ Y : ℝ} {H : ∀ s : Finset I, Fin m → D → (s → D) → ℝ}

theorem six (order : Fintype.card I = 5) (t : normSq T ≤ 1) (hq : Block q)
    (support : Support p T) (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : ∀ s, 0 < b s) (hg : ∀ s, 0 < g s)
    (low1 : ∀ s : Finset I, s.card = 1 → b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ b₁)
    (low2 : ∀ s : Finset I, s.card = 2 → b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ b₂)
    (fit : ∀ s : Finset I, s.card = 1 → First s p W U l (H s) n (b s) (ThresholdCell.error s D n δ (g s)) d r e)
    (axes : ∀ s : Finset I, s.card = 1 → ∀ i, mass (H s i) ≤ 1)
    (simultaneous : Captures W l q (2*|δ|/(1/d^2)) c)
    (pairs : Sizes T 2 z)
    (rel : Pairs W l U) (eq : d = Fintype.card D) (hc : 0 ≤ c) (h : c ≤ 1/d)
    (cap : ∀ s : Finset I, s.card = 2 → Narrow q U l n (b s) (ThresholdCell.error s D n δ (g s)) d c v ζ) (hζ : 0 ≤ ζ)
    (hf : 0 < f) (hr : 0 ≤ r) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (term1 : 2*(2*e+20*r/d+8*((m:ℝ)*z)) ≤ y)
    (term2 : 4*(f+3*(v*(4/d))) ≤ y)
    (price1 : w M * b₁ ≤ Y) (price2 : w M ^ 2 * b₂ ≤ Y)
    (hm : w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : ShortRemainders.cost M D y z Y ≤ ρ)
    (spare : let d' : ℝ := Fintype.card D
      d'*charge (2/(Fintype.card M:ℝ)) (d'^3*((4/d)/f)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ s : Finset I, s.card = 2 ∧
        Escape M s U l n (b s) (ThresholdCell.error s D n δ (g s)) ζ (4/d) f ρ τ μ := by
  have hd : 0 < d := by rw [eq];positivity
  have ha : 0 ≤ 4/d := by positivity
  have one := CaptureSlot.single t o u hq eq hc h simultaneous
  exact MovingChoice.six order t hq support o u hn hb hg low1 low2
    (fun s k => first (fit s k) o rel hd hr he) axes
    (fun s _ => left_cut hq ha (one none) s) (fun _ k => right_cut hq ha one k) pairs
    (fun s _ => of_tensor ha one s) rel eq hc h cap hζ ha hf hr he hz hy hY h₁ h₂
    term1 term2 price1 price2 hm hρ hτ budget spare pad

end Growth.LocalSix
end
