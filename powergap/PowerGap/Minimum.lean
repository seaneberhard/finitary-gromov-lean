/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! A deterministic second-derivative argument for selecting one vector.
We work on real coordinate spaces and record the first two derivatives
on coordinate lines. At a minimum the Ornstein–Uhlenbeck operator is
nonnegative. A quadratic penalty ensures attainment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open scoped Topology

theorem second_nonneg {f g : ℝ → ℝ} {b : ℝ}
    (minimum : ∀ t, f 0 ≤ f t) (first : ∀ t, HasDerivAt f (g t) t)
    (second : HasDerivAt g b 0) : g 0 = 0 ∧ 0 ≤ b := by
  have loc : IsLocalMin f 0 := Eventually.of_forall minimum
  have eq := loc.hasDerivAt_eq_zero (first 0)
  refine ⟨eq,?_⟩
  by_contra! bad
  have drop := (second.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const bad
  obtain ⟨u,hu,dec⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp drop
  have ct : Continuous f := continuous_iff_continuousAt.mpr fun x => (first x).continuousAt
  obtain ⟨c,hc,d⟩ := exists_hasDerivAt_eq_slope f g (show 0 < u from hu)
    ct.continuousOn (fun x _ => first x)
  have neg : slope g 0 c < 0 := dec hc
  rw [slope_def_field,eq,sub_zero,sub_zero,d] at neg
  exact (div_nonneg (div_nonneg (sub_nonneg.mpr (minimum u))
    (sub_nonneg.mpr (show 0 < u from hu).le)) hc.1.le).not_gt neg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def line (x : ι → ℝ) (i : ι) (t : ℝ) := x + t • Pi.single i (1:ℝ)

omit [Fintype ι] in
theorem line_zero (x : ι → ℝ) (i : ι) : line x i 0 = x := by simp [line]

omit [Fintype ι] in
theorem line_deriv (x : ι → ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s => line x i s j) ((Pi.single i (1:ℝ) : ι → ℝ) j) t := by
  simpa only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
    (((hasDerivAt_id' t).mul_const ((Pi.single i (1:ℝ) : ι → ℝ) j)).const_add (x j))

/-- A nonnegative continuous function with explicit first and second
derivatives along the coordinate lines. -/
structure Potential (ι : Type) [Fintype ι] [DecidableEq ι] where
  f : (ι → ℝ) → ℝ
  d : (ι → ℝ) → ι → ℝ
  dd : (ι → ℝ) → ι → ℝ
  nonneg : ∀ x, 0 ≤ f x
  cont : Continuous f
  first : ∀ x i t, HasDerivAt (fun u => f (line x i u)) (d (line x i t) i) t
  second : ∀ x i t, HasDerivAt (fun u => d (line x i u) i) (dd (line x i t) i) t

namespace Potential

def op (P : Potential ι) (x : ι → ℝ) := ∑ i, (P.dd x i - x i * P.d x i)

theorem at_minimum (P : Potential ι) (x : ι → ℝ)
    (min : ∀ y, P.f x ≤ P.f y) : 0 ≤ P.op x := by
  refine sum_nonneg fun i _ => ?_
  obtain ⟨e,h⟩ := second_nonneg (g := fun t => P.d (line x i t) i)
    (by intro t; simpa only [Function.comp_apply,line_zero] using min (line x i t))
    (P.first x i) (P.second x i 0)
  rw [line_zero] at e h
  simpa only [e,mul_zero,sub_zero] using h

def add (P Q : Potential ι) : Potential ι where
  f x := P.f x + Q.f x
  d x i := P.d x i + Q.d x i
  dd x i := P.dd x i + Q.dd x i
  nonneg x := add_nonneg (P.nonneg x) (Q.nonneg x)
  cont := P.cont.add Q.cont
  first x i t := (P.first x i t).add (Q.first x i t)
  second x i t := (P.second x i t).add (Q.second x i t)

theorem op_add (P Q : Potential ι) (x : ι → ℝ) :
    (P.add Q).op x = P.op x + Q.op x := by
  unfold op
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [add]; ring

variable {J : Type}

def total (s : Finset J) (P : J → Potential ι) : Potential ι where
  f x := ∑ j ∈ s, (P j).f x
  d x i := ∑ j ∈ s, (P j).d x i
  dd x i := ∑ j ∈ s, (P j).dd x i
  nonneg x := sum_nonneg fun j _ => (P j).nonneg x
  cont := continuous_finsetSum _ (fun j _ => (P j).cont)
  first x i t := HasDerivAt.fun_sum (A := fun j r => (P j).f (line x i r))
    fun j _ => (P j).first x i t
  second x i t := HasDerivAt.fun_sum (A := fun j r => (P j).d (line x i r) i)
    fun j _ => (P j).second x i t

theorem op_total (s : Finset J) (P : J → Potential ι) (x : ι → ℝ) :
    (total s P).op x = ∑ j ∈ s, (P j).op x := by
  simp only [op,total,mul_sum,← sum_sub_distrib]
  rw [sum_comm]

def quadratic (ι : Type) [Fintype ι] [DecidableEq ι] : Potential ι where
  f x := ∑ i, (x i)^2
  d x i := 2*x i
  dd _ _ := 2
  nonneg x := sum_nonneg fun i _ => sq_nonneg _
  cont := continuous_finsetSum _ (fun j _ => (continuous_apply j).pow _)
  first x i t := by
    have h := HasDerivAt.fun_sum (u := (univ : Finset ι)) (A := fun j s => line x i s j ^ 2)
      (fun j _ => (line_deriv x i j t).pow 2)
    exact h.congr_deriv (by simp [Pi.single_apply])
  second x i t := by
    simpa using (line_deriv x i i t).const_mul 2

theorem quadratic_bound (x : ι → ℝ) :
    (quadratic ι).op x ≤ 2 * Fintype.card ι := by
  have h : ∀ i : ι, (2:ℝ) - x i * (2*x i) ≤ 2 := fun i => by nlinarith [sq_nonneg (x i)]
  simpa [op,quadratic,mul_comm] using sum_le_sum (s := univ) (fun i _ => h i)

theorem exists_good (P : Potential ι) : ∃ x, -(2 * (Fintype.card ι:ℝ)) ≤ P.op x := by
  let Q := P.add (quadratic ι)
  let b := Q.f 0 + 1
  have bp : 0 ≤ b := add_nonneg (Q.nonneg _) zero_le_one
  let s := Set.univ.pi (fun _ : ι => Set.Icc (-b) b)
  have zero : (0 : ι → ℝ) ∈ s := fun _ _ => ⟨neg_nonpos.mpr bp,bp⟩
  obtain ⟨x,_,m⟩ := (isCompact_univ_pi (s := fun _ : ι => Set.Icc (-b) b)
    (fun _ => isCompact_Icc)).exists_isMinOn ⟨_,zero⟩ Q.cont.continuousOn
  have min (y : ι → ℝ) : Q.f x ≤ Q.f y := by
    by_cases h : Q.f 0 ≤ Q.f y
    · exact (m zero).trans h
    apply m
    intro i _
    have hy : y i ^ 2 ≤ (quadratic ι).f y :=
      single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have py : (quadratic ι).f y ≤ Q.f y := le_add_of_nonneg_left (P.nonneg _)
    change -b ≤ y i ∧ y i ≤ b
    unfold b
    constructor <;> nlinarith [sq_nonneg (y i-1/2),sq_nonneg (y i+1/2)]
  have h := Q.at_minimum x min
  rw [show Q = P.add (quadratic ι) from rfl,op_add] at h
  exact ⟨x,by linarith [quadratic_bound x]⟩

end Potential

end BGT.Gap.Power.Test
