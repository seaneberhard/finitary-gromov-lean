/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import PowerGap.IntervalLongerOrbitExclusion
public import PowerGap.IntervalLongerSelect
public import PowerGap.IntervalLongerWidth
public import PowerGap.IntervalRankBlock
public import PowerGap.IntervalRankUpgrade
public import PowerGap.IntervalSmallInitial
public import PowerGap.PilotPrelude
public import PowerGap.StrongStages

/-! Exclude a small surviving block using a second rank selection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t u v d i j q : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s y : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {ρ : ℝ}
variable [DecidableEq (Rot F)]
variable {big : 6000001 ≤ t} {r : ℕ}

theorem longer_seed (a : SecondBlock big i r ρ s A) (b : 6000001 ≤ v)
    (le : v^293723 ≤ t^2579997) :
    2^(finrank ℝ F*v^293723) ≤ price s A ((Longer.outer b).ρ 0) := by
  have f : (Longer.outer b).ρ 0 ≤ ρ := by
    apply le_trans _ a.wide
    change widthAt (v^300001) 4 0 ≤ _
    simp only [widthAt,Nat.cast_zero,zero_div,sub_zero,le_refl]
  refine le_trans ?_ (a.bits.trans ?_)
  · exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ le).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨g,card,col⟩ := realization s (fun x => op (A x)) ((Longer.outer b).ρ 0)
  exact cells.bound ⟨g,card,fun x h y h' ne eq => (col x h y h' ne eq).trans f⟩

theorem longer_eliminate (a : SecondBlock big i r ρ s A)
    (base : divisorBase ≤ t) : t^2635000 < finrank ℝ F := by
  by_contra! dim
  have b : 0 < t := by omega
  obtain ⟨v,l,x,y⟩ := Fractional.round (T:=t) (D:=300001) (n:=t^2635100)
    (by decide) ((by decide : 2*300001+1 ≤ 6000001).trans big)
      (Nat.pow_le_pow_right b (by decide))
  have upper : v^300001 ≤ t^(2635100+1) := by
    rw [pow_succ' t 2635100]
    exact y.trans (Nat.mul_le_mul_right (t^2635100) (by omega : 2 ≤ t))
  have price : v^293723 ≤ t^2579997 :=
    pilot_compare (r:=2635100) b upper (by decide)
  have span : v^293699 ≤ t^2579975 :=
    pilot_compare (r:=2635100) b upper (by decide)
  have short : v^56818 ≤ t^505500 :=
    pilot_compare (r:=2635100) b upper (by decide)
  have high : t^5580004 ≤ v^635275 :=
    pilot_fine (r:=2635100) b x (by decide)
  have below : finrank ℝ F ≤ v^300001 :=
    dim.trans ((Nat.pow_le_pow_right b (by decide : 2635000 ≤ 2635100)).trans x)
  have low : Longer.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Longer.Sketch.primeCutoff_eq,primeCutoff_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : Longer.Sketch.divisorBase ≤ divisorBase := by
    rw [Longer.Sketch.divisorBase_eq,divisorBase_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) low) _
  obtain ⟨q,qp,len,bad⟩ := longer_select (big.trans l) (price.trans a.rank) below
    (Longer.no_ready (m:=v^300001) (big.trans l) (start.trans (base.trans l))
    (fun z => Longer.Sketch.no_design v (Longer.Sketch.design_block z)))
    (longer_seed a (big.trans l) price)
  exact bad (pressure_saved big (a.reserve.resolve_left (not_lt.mpr dim)) a.control qp len short span high)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The stopping block has the required density at its chosen threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem rank_stop (dim : finrank ℝ F ≤ t^3000001) (idx : i < stageCount t)
    (bits : t^5580000 ≤ 32*t^3000001*finrank ℝ F)
    (dens : Dense (t^3000001) (t^5580000) (finrank ℝ F)
      (finrank ℝ F) (price s A ((outer big).ρ i)))
    (reserve : t^2635000 < finrank ℝ F ∨ i+t^187000 < stageCount t)
    (stop : ¬ ConvexSplit (outer big) (t^2577949) t blockRank i s A) (ctrl : Pressure big i s A 2) :
    SecondBlock big i (blockRank (Nat.log t (finrank ℝ F))) ((outer big).ρ i) s A := by
  have p : 0 < t := by omega
  have hi : i*t^2784991 < t^3000001 := by
    refine (Nat.mul_lt_mul_of_pos_right idx (by positivity : 0 < t^2784991)).trans_eq ?_
    unfold stageCount
    rw [← pow_add]
  have width := outer_width big hi
  exact ⟨dim,idx,reserve,rank_entry big _ bits,rfl,by linarith only [width],by linarith only [width],
    dens.linear_bits big (by decide),second_stable big stop,ctrl.weaken⟩

end BGT.Gap.Power.Rotations.Interval
end

/-! Scalar stages for either split threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {n : ℕ}

def blockTrack (t i h : ℕ) := stepError (gap (reservedStages t) (tower t 319050) i) (tower t 319035) h
theorem block_limit (big : 6000001 ≤ t) (i : ℕ) :
    (outer big).δ i*(tower t 319035)^24 ≤ (outer big).τ i := by
  let z := tower t 319050
  let B := tower t 319035
  change gap _ z i*B^24 ≤ cut _ z i
  have zp : 0 < z := tower_pos _ _
  have b : 3 ≤ B := le_trans (by norm_num) (tower_big big 319035 (by decide))
  have fit : 3*B^24 ≤ z := (mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ B^24)).trans
      ((pow_succ' B 24).symm.le.trans (tower_raise big (by decide) (by omega)))
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact fit


theorem block_δ (big : 6000001 ≤ t) (i : ℕ) : 0 < (outer big).δ i := by
  change 0 < gap _ (tower t 319050) i
  have p := tower_pos t 319050
  unfold gap
  positivity

def blockStages (r : ℕ) (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (hi : i < stageCount t) :
    Stages n (t^r) ((outer big).τ i) :=
  scaleStages (pow_pos (by omega : 0 < t) _) (tower_one t 4) (strong_dim big dim 4 (by decide))
    (le_trans (by norm_num) (tower_big big 319035 (by decide)))
    (tower_raise big (by decide) (by omega)) (block_δ big i).le (block_limit big i)
    ((stageCount_range big hi).2.trans (by norm_num))


theorem block_base (big : 6000001 ≤ t) (i h : ℕ) :
    (outer big).δ i ≤ blockTrack t i h :=
  le_mul_of_one_le_right (block_δ big i).le (one_le_pow₀ (one_le_pow₀ (tower_one _ _)))

theorem block_width {ρ : ℝ} (big : 6000001 ≤ t) (hi : i < stageCount t)
    (w : 7/20000 ≤ ρ) {h : ℕ} (low : h ≤ 2) :
    (weak big).ρ 0 + 4*blockTrack t i h + ((2:ℝ)^18)⁻¹ ≤ ρ := by
  have b := tower_big big 319035 (by decide)
  have a := stepError_hold (le_trans (by norm_num) b) (block_δ big i).le (block_limit big i) low
  have l := (stageCount_range big hi).2
  have u : (weak big).ρ 0 = 3/10000 := by
    change widthAt (t^300000) 3 0 = _
    norm_num [widthAt]
  have e : blockTrack t i h ≤ 1/1600000 := by
    change stepError ((outer big).δ i) (tower t 319035) h ≤ _
    linarith only [a.1,a.2,l]
  linarith only [w,u,e]

def adjustedWidth (t i h q : ℕ) : ℝ :=
  16*(q:ℝ)*blockTrack t i h + 2*(((2^(t^2579975):ℕ):ℝ)^100)⁻¹

end BGT.Gap.Power.Rotations.Interval
end

/-! After a scalar restriction, the discarded corner is affordable at the prescribed rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


variable {v r h : ℕ}

theorem second_price (big : 6000001 ≤ t) (rank : t^v ≤ d) (lo : 2635000 ≤ v)
    (fit : r+r+1 ≤ v+2579997) (low : h ≤ 2) :
    h*t^(cellIndex t d)+(18+3)*(h*t^r*(h*t^r)) ≤ d*t^2579997 := by
  have tp : 0 < t := by omega
  have debit : 2*(h*t^(cellIndex t d)) ≤ d*t^2579997 :=
    cell_payment big ((Nat.pow_le_pow_right tp (by omega : 2579996 ≤ v)).trans rank) low
  have last : 2*((18+3)*(h*t^r*(h*t^r))) ≤ t^v*t^2579997 := by
    rw [show 2*((18+3)*(h*t^r*(h*t^r))) = (42*h*h)*(t^r*t^r) by ring,
      ← pow_add,← pow_add]
    have b : 42*h*h ≤ t := by
      have u := Nat.mul_le_mul (Nat.mul_le_mul_left 42 low) low
      omega
    exact (Nat.mul_le_mul_right _ b).trans
      ((pow_succ' t _).symm.le.trans (Nat.pow_le_pow_right tp fit))
  have bound := last.trans (Nat.mul_le_mul_right _ rank)
  omega

theorem second_room (big : 6000001 ≤ t) (rank : t^v ≤ d) (fit : r < v) :
    3*t^r ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t r).symm.le.trans ((Nat.pow_le_pow_right (by omega) fit).trans rank))

theorem second_left (big : 6000001 ≤ t) {n a : ℕ} (rank : t^(a+1) ≤ d) (fit : r < a)
    (low : h ≤ 2) (loss : d ≤ n+h*t^r) : t^a ≤ n := by
  have p : 0 < t := by omega
  have b : h*t^r ≤ t^a :=
    (Nat.mul_le_mul_right _ (low.trans (by omega : 2 ≤ t))).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right p fit))
  have c := power_add (k := a+1) (a := a) (b := a) (by omega : 2 ≤ t)
    (by omega) (by omega)
  omega

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.scale (a : SecondBlock big i r ρ s A) (high : t^2635000 < finrank ℝ F) :
    let e := Nat.log t (finrank ℝ F)
    t^e ≤ finrank ℝ F ∧ 2635000 ≤ e ∧ r + 1 < e ∧ r + r + 1 ≤ e + 2579997 := by
  have p : 1 < t := by omega
  have lo := Nat.le_log_of_pow_le p high.le
  have hi := (Nat.log_mono_right (b := t) a.dim).trans_eq (Nat.log_pow p 3000001)
  have pos : 0 < finrank ℝ F := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  rw [a.range]
  exact ⟨Nat.pow_log_le_self _ pos.ne',lo,blockRank_budget lo hi⟩

theorem SecondBlock.room (a : SecondBlock big i r ρ s A) (high : t^2635000 < finrank ℝ F) : 3*t^r ≤ finrank ℝ F := by
  obtain ⟨base,_,low,_⟩ := a.scale high
  exact second_room big base (by omega)

theorem SecondBlock.price (a : SecondBlock big i r ρ s A) (high : t^2635000 < finrank ℝ F) (low : h ≤ 2) :
    h*t^(cellIndex t (finrank ℝ F))+(18+3)*(h*t^r*(h*t^r)) ≤ finrank ℝ F*t^2579997 := by
  obtain ⟨base,lo,_,fit⟩ := a.scale high
  exact second_price big base lo fit low

theorem SecondBlock.remaining (a : SecondBlock big i r ρ s A) (high : t^2635000 < finrank ℝ F) (low : h ≤ 2)
    (loss : finrank ℝ F ≤ d+h*t^r) :
    t^2579996 ≤ d ∧ t^2634999 ≤ d ∧ t^r ≤ t^(splitSize t d) := by
  obtain ⟨base,lo,small,_⟩ := a.scale high
  have p : 1 < t := by omega
  let e := Nat.log t (finrank ℝ F)
  have z : t^(e-1) ≤ d :=
    second_left big (by rw [show e-1+1 = e by unfold e;omega]; exact base)
      (by unfold e;omega) low loss
  have long : 2635000 ≤ e := Nat.le_log_of_pow_le p high.le
  refine ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans z,
    (Nat.pow_le_pow_right (by omega) (by omega)).trans z,?_⟩
  rw [a.range,blockRank_agrees lo]
  exact Nat.pow_le_pow_right (by omega) (splitAt_mono (Nat.le_log_of_pow_le p z))

end BGT.Gap.Power.Rotations.Interval
end

/-! The remaining rotation problem after scalar selection. The original alphabet no longer appears. Every cheap partition has a cell on which all scalar tests apply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {A : I → Rot F} {B : I → Rot E} {s u : Finset I}
  {J K : E →L[ℝ] E} {w r t i h : ℕ} {ρ τ ε η : ℝ}
  {L R : E →ₗᵢ[ℝ] F} {p : Stages (finrank ℝ F) r τ}

def ScalarCells (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (r w : ℕ)
    (τ ε η : ℝ) : Prop :=
  ∀ f : I → ℕ, (s.image f).card ≤ 2^w →
    ∃ u ⊆ s, u.Nonempty ∧ (∀ i ∈ u, ∀ j ∈ u, f i = f j) ∧
      ∀ b ∈ u, Rigid u (fun i => op ((B b)⁻¹*B i)) r τ ∧
        ∀ Y, Controlled u (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η

theorem ScalarBlock.cells (a : ScalarBlock s A w ρ p h u B L R J K)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (room : 3*r ≤ finrank ℝ F)
    (ne : u.Nonempty) :
    ScalarCells u B J K r w (τ-4*p.track h) (p.test h) p.error := by
  intro f cost
  obtain ⟨v,sub,d,cheap,c⟩ := select_color f u (fun x => op (A x)) ρ ne
  have use : price u A ρ ≤ 2^w*price v A ρ :=
    cheap.trans (Nat.mul_le_mul_right _ cost)
  exact ⟨v,sub,d,c,fun b hb => ⟨(a.test stable room sub use hb).hard,
    a.scalar v sub use b hb⟩⟩

omit [Finite I] in
theorem ScalarCells.uniform (a : ScalarCells s B J K r w τ ε η) :
    ∃ b ∈ s, Rigid s (fun i => op ((B b)⁻¹*B i)) r τ ∧
      ∀ Y, Controlled s (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η := by
  have m : (s.image (fun _ => (0:ℕ))).card ≤ 2^w := by
    exact (card_le_card (show s.image (fun _ => (0:ℕ)) ⊆ {0} from
      fun _ hx => by obtain ⟨_,_,rfl⟩ := mem_image.mp hx; simp)).trans
        ((card_singleton 0).le.trans (one_le_pow₀ (by decide)))
  obtain ⟨u,sub,⟨b,hb⟩,_,ok⟩ := a _ m
  obtain ⟨r',k⟩ := ok b hb
  refine ⟨b,sub hb,fun P test => r' P (fun i hi => test i (sub hi)),fun Y y => ?_⟩
  exact k Y ⟨y.bound,fun i hi => y.fixed _ (sub hi)⟩

structure Ready [DecidableEq (Rot E)] (big : 6000001 ≤ t) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E) : Prop where
  scale : Sketch.divisorBase ≤ t
  index : i < stageCount t
  stage : h ≤ 2
  dim : finrank ℝ E ≤ t^3000001
  rank : t^2579996 ≤ finrank ℝ E
  reserve : t^2634999 ≤ finrank ℝ E
  size : 2^(t^5159994) ≤ price s B ((weak big).ρ 0)
  bits : 2^(finrank ℝ E*t^2579997) ≤ price s B ((weak big).ρ 0)
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  cells : ScalarCells s B J K (t^(splitSize t (finrank ℝ E))) (t^(cellIndex t (finrank ℝ E)))
    ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 319035) (tower t 4)⁻¹
  cap : ∀ q : ℕ, 2*q ≤ 2^(t^2579975) →
    Cap s B q (2^(t^5580004)) (adjustedWidth t i h q)

def ReadyBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K

end BGT.Gap.Power.Rotations.Interval
end

/-! Passing a scalar restriction through the two choices of minimum rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {ρ : ℝ} {r h : ℕ}

omit [Finite I] in
theorem ScalarCells.widen {m k : ℕ} {τ ε η : ℝ} (a : ScalarCells u B J K r m τ ε η)
    (le : r ≤ k) : ScalarCells u B J K k m τ ε η := by
  intro f fee
  obtain ⟨w,sub,ne,c,g⟩ := a f fee
  refine ⟨w,sub,ne,c,fun x hx => ⟨?_,?_⟩⟩
  · intro P p
    exact ((g x hx).1 P p).imp (fun e => e.trans_le le) (fun e => e.trans_le le)
  intro Y y
  obtain ⟨b,c,d,e,z⟩ := (g x hx).2 _ y
  exact ⟨b,c,d,e,z.relax (Nat.mul_le_mul_left _ le) le_rfl⟩

variable {big : 6000001 ≤ t} [DecidableEq (Rot F)]

omit [FiniteDimensional ℝ E] in
theorem SecondBlock.mass (a : SecondBlock big i r ρ s A) (high : t^2635000 < finrank ℝ F)
    (b : Retained s A (t^(cellIndex t (finrank ℝ F))) ρ (blockStages r big a.dim a.index) h u B L R) :
    2^(finrank ℝ F*t^2579997) ≤ Rotations.price u B ((weak big).ρ 0) := by
  have ne : u.Nonempty := by
    have e := (by positivity : 0 < (2:ℕ)^(2*(finrank ℝ F*t^2579997))).trans_le
      (a.bits.trans b.price_ok)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left e).trans_le (cost_le_card _ _ _))
  have dp := (block_δ big i).le.trans (block_base big i h)
  have wp : 0 ≤ (weak big).ρ 0 := by
    change 0 ≤ widthAt (t^300000) 3 0
    norm_num [widthAt]
  have f := b.track.square_price ne wp dp (block_width big a.index a.width b.stage) b.rank
  have cost := a.bits.trans (b.price_ok.trans (Nat.mul_le_mul_left _ f))
  rw [← mul_assoc (2^(h*t^(cellIndex t (finrank ℝ F)))),← pow_add] at cost
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^(h*t^(cellIndex t (finrank ℝ F))+(18+3)*(h*t^r*(h*t^r))))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) cost
  have k := a.price high b.stage
  omega

omit [Finite I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Pressure.adjust [DecidableEq (Rot E)] (cap : Pressure big i s A 4)
    (sub : u ⊆ s) (a : Tracks u A B L R (blockTrack t i h))
    (q : ℕ) (len : 2*q ≤ 2^(t^2579975)) : Cap u B q (2^(t^5580004)) (adjustedWidth t i h q) := by
  have p := block_δ big i
  have d := block_base big i h
  refine (cap q len).pullback a sub (p.le.trans d) (by positivity) ?_
  unfold adjustedWidth
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg q : 0 ≤ (q:ℝ)),
    mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p.le]

end BGT.Gap.Power.Rotations.Interval
end

/-! One obstruction for the two ranges, with the same cap on relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.ready (a : SecondBlock big i r ρ s A)
    (scale : Sketch.divisorBase ≤ t) : ReadyBlock t := by
  classical
  have tp : 0 < t := by omega
  have high := Sketch.longer_eliminate a scale
  obtain ⟨h,E,e₁,e₂,e₃,u,B,L,R,J,K,b⟩ :=
    scalar_block a.stable (a.room high) (blockStages r big a.dim a.index)
  obtain ⟨rank,reserve,allow⟩ := a.remaining high b.stage b.rank
  have out := a.mass high b.toRetained
  have size := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t^5159994 ≤ finrank ℝ F*t^2579997 from
      (pow_add t 2579997 2579997).le.trans (Nat.mul_le_mul_right _ a.rank))).trans out
  have inc := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have bits := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ inc)).trans out
  have ne : u.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^5159994)).trans_le
    (size.trans (cost_le_card _ _ _)))
  refine ⟨big,I,E,_,e₁,e₂,e₃,_,i,h,u,B,J,K,scale,a.index,b.stage,inc.trans a.dim,
    rank,reserve,size,bits,b.units,b.left,b.right,?_,
    a.control.adjust b.sub b.track⟩
  intro f cost
  exact ((ScalarBlock.cells b a.stable (a.room high) ne).widen allow) f
    (cost.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (cell_mono inc))))

omit [DecidableEq (Rot F)] in
theorem no_ready {m : ℕ} (big : 6000001 ≤ t) (scale : Sketch.divisorBase ≤ t) (h : ¬ ReadyBlock t) :
    Sketch.ReserveExpansion (t^2635000) (t^187000) (outer big) (t^2577949) t (stageCount t) blockRank (2^(t^2579975)) (t^5580004) m := by
  intro I E f e₁ e₂ e₃ d i s U _ dim _ idx bits dens _ keep stop
  by_contra! no
  have ctrl : Pressure big i s U 2 := by
    intro q len u sub sep
    exact le_of_not_gt fun large => by
      obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
      exact (sep X hx Y hy ne).not_ge small
  have a := rank_stop dim idx bits dens keep stop ctrl
  exact h (a.ready scale)

end BGT.Gap.Power.Rotations.Interval
end

/-! Recording a nearly invariant subspace and making all its vectors almost fixed after one restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

def act (U : Rot E) (X : E →L[ℝ] E) := op U * X * op U⁻¹

theorem act_isometry (U : Rot E) (X Y : E →L[ℝ] E) :
    ‖act U X-act U Y‖ = ‖X-Y‖ := by
  rw [act,act,← sub_mul,← mul_sub,op_right,op_left]

theorem act_mul (U V : Rot E) (X : E →L[ℝ] E) : act (U*V) X = act U (act V X) := by
  rw [act,act,act,map_mul,mul_inv_rev,map_mul]
  simp only [mul_assoc]

theorem comm_relative (U V : Rot E) (X : E →L[ℝ] E) :
    commError X (U⁻¹*V) = ‖act U X-act V X‖ := by
  rw [commError_as_conjugate,← act_isometry U]
  change ‖act U X-act U (act (U⁻¹*V) X)‖ = _
  rw [← act_mul,mul_inv_cancel_left]

theorem act_rebase (W U V : Rot E) (X : E →L[ℝ] E) :
    ‖act (W⁻¹*U) X-act (W⁻¹*V) X‖ = commError X (U⁻¹*V) := by
  rw [act_mul,act_mul,act_isometry,comm_relative]

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record (a : Fixed s A P.starProjection δ) (_dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => compress P (op (A i))
  have m := unit_family_cost s C (fun _ _ => (compress_le P _).trans (norm_op _)) l
  rw [BGT.Walks.end_dim] at m
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.matrix_space (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  have ep := le_trans (by positivity) fit
  exact (k _).trans ((h _ (sub hb) _ (sub hi) (same _ hb _ hi) v).trans
    (mul_le_of_le_one_right ep norm))

end BGT.Gap.Power.Rotations.Interval
end

/-! For each test vector record only its own orbit in the nearly invariant space. The logarithmic cost is linear in the dimension of that space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record_one (a : Fixed s A P.starProjection δ) (dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w) (v : P) (norm : ‖v‖ ≤ 1) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ‖A i v - A j v‖ ≤ ε := by
  let C := fun i => compress P (op (A i)) v
  have b (i : I) : ‖C i‖ ≤ 1 :=
    ((compress P (op (A i))).le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((compress_le P _).trans (norm_op _))).trans norm)
  have m := unit_family_cost s C (fun i _ => b i) l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq
  have e : ‖(C i:F) - (C j:F)‖ ≤ ((2:ℝ)^l)⁻¹ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact close_in_cell (by positivity) h i hi j hj eq
  refine (three_distances (A i v) (A j v) (C i:F) (C j:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      linarith only [mul_le_of_le_one_right dp norm,fit])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.fixed_vector (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_one (fixed z hz) dp fit room v norm
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  exact (k _).trans (h _ (sub hb) _ (sub hi) (same _ hb _ hi))

end BGT.Gap.Power.Rotations.Interval
end

/-! The linear cost of recording a single orbit in the upper spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i h m : ℕ} {big : 6000001 ≤ t}

theorem scale_floor (big : 6000001 ≤ t) (i : ℕ) :
    (tower t 2579970)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 319050
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(reservedStages t+2) ≤ tower t 2579970 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost {d : ℕ} (big : 6000001 ≤ t) (dim : m ≤ t^890000) :
    (t^2579970+3)*m ≤ t^(cellIndex t d) := by
  have tp : 0 < t := by omega
  have a : t^2579970+3 ≤ t^2579971 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a dim).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (le_trans (by decide) (cell_base _ _))

theorem record_fits (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 2579970)⁻¹+2*(blockTrack t i h*tower t 319010) ≤
      blockTrack t i h*tower t 319035 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 319010 ≤ tower t 319035 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 319010 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 319010)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      blockTrack t i h*tower t 319010)
    (dim : finrank ℝ P ≤ t^890000)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.cells.fixed_vector R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations.Interval
end

/-! Real tensors of order two as matrices. The action on the two slots becomes orthogonal conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E) :=
  (TensorProduct.lift (LinearMap.mk₂ ℝ (fun x : E => fun y : F => rankOne ℝ x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))).toContinuousLinearMap

theorem mat_pure (x : E) (y : F) : mat (x ⊗ₜ[ℝ] y) = rankOne ℝ x y := by
  unfold mat
  rw [LinearMap.coe_toContinuousLinearMap',TensorProduct.lift.tmul]
  rfl

theorem mat_inner (t : E ⊗[ℝ] F) (x : E) (y : F) : ⟪mat t y,x⟫ = ⟪t,x ⊗ₜ[ℝ] y⟫ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [mat_pure,rankOne_apply,real_inner_smul_left,TensorProduct.inner_tmul,mul_comm]
  | add u v a b => rw [map_add,add_apply,inner_add_left,inner_add_left,a,b]

theorem mat_bound : ‖(mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E))‖ ≤ 1 := by
  apply opNorm_le_bound₂ _ zero_le_one
  intro t y
  by_cases e : mat t y = 0
  · rw [e,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr e)
  rw [← sq,← real_inner_self_eq_norm_sq,mat_inner]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm (𝕜 := ℝ) t (mat t y ⊗ₜ[ℝ] y)).trans_eq ?_
  rw [norm_tmul,one_mul]; ring

set_option maxHeartbeats 500000 in
theorem mat_op (t : E ⊗[ℝ] F) : ‖mat t‖ ≤ ‖t‖ :=
  ((mat (E := E) (F := F)).le_opNorm t).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mat_bound (E := E) (F := F)))

theorem mat_act (U : Rot E) (t : E ⊗[ℝ] E) :
    mat (congrIsometry U U t) = act U (mat t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change mat (U x ⊗ₜ[ℝ] U y) = _
    rw [mat_pure,mat_pure]
    ext z
    change rankOne ℝ (U x) (U y) z = U (rankOne ℝ x y (U.symm z))
    rw [rankOne_apply,rankOne_apply,map_smul,← U.inner_map_map y (U.symm z),
      U.apply_symm_apply]
  | add u v a b => rw [map_add,map_add,map_add,a,b,act,act,act,mul_add,add_mul]

theorem mat_injective :
    Function.Injective (mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E)) := by
  intro u v h
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,← mat_inner,h]

end BGT.Gap.Power.Rotations.Interval
end

/-! Basis-independent Hilbert–Schmidt identities and the quantitative matrix-space test for the scalar block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι]

theorem mat_frame (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    mat (∑ i, D (b i) ⊗ₜ[ℝ] (b i)) = D := by
  ext v
  rw [map_sum,_root_.sum_apply]
  simp only [mat_pure,rankOne_apply]
  conv => rhs; rw [← b.sum_repr' v]
  rw [map_sum]
  simp only [map_smul]

theorem rebuild (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ∑ i, mat T (b i) ⊗ₜ[ℝ] (b i) = T :=
  mat_injective (mat_frame _ _)

def vec (D : F →L[ℝ] E) :=
  let b := stdOrthonormalBasis ℝ F
  ∑ i, D (b i) ⊗ₜ[ℝ] (b i)

theorem mat_vec (D : F →L[ℝ] E) : mat (vec D) = D :=
  mat_frame _ _

theorem vec_mat (T : E ⊗[ℝ] F) : vec (mat T) = T :=
  rebuild _ _

theorem pair_inner (b : OrthonormalBasis ι ℝ F) (T S : E ⊗[ℝ] F) :
    ⟪T,S⟫ = ∑ i, ⟪mat T (b i),mat S (b i)⟫ := by
  conv => lhs; rw [← rebuild b S]
  simp only [inner_sum,mat_inner]

theorem pair_norm (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ‖T‖^2 = ∑ i, ‖mat T (b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,pair_inner b]
  simp only [real_inner_self_eq_norm_sq]

theorem vec_norm (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    ‖vec D‖^2 = ∑ i, ‖D (b i)‖^2 := by rw [pair_norm b,mat_vec]

theorem vec_bound (D : F →L[ℝ] E) : ‖vec D‖^2 ≤ finrank ℝ F * ‖D‖^2 := by
  let b := stdOrthonormalBasis ℝ F
  rw [vec_norm b]
  have h (i) (_ : i ∈ univ) : ‖D (b i)‖^2 ≤ ‖D‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((D.le_opNorm _).trans_eq (by
      rw [b.orthonormal.norm_eq_one,mul_one])) 2
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] [DecidableEq (Rot E)] {t i h : ℕ} {big : 6000001 ≤ t}
  {s : Finset I} {B : I → Rot E} {J K : E →L[ℝ] E} {P : Submodule ℝ (E ⊗[ℝ] E)}

theorem Ready.pair_space (a : Ready big i h s B J K)
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (congrIsometry U U) ≤
      blockTrack t i h*tower t 319010)
    (dim : finrank ℝ P ≤ t^890000)
    (v : E ⊗[ℝ] E) (mem : v ∈ P) (norm : ‖v‖ ≤ 1) :
    Fits (mat v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.matrix_space (fun U => congrIsometry U U) mat mat_bound mat_act fixed dim ⟨v,mem⟩ norm

end BGT.Gap.Power.Rotations.Interval
end
