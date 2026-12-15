import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! # Integration by parts in a coordinate of a finite real product

Split off one coordinate by a volume-preserving equivalence, obtain scalar
slice integrability by Fubini, and use the integrable-product version of
integration by parts. No separate boundary-limit hypothesis is needed.
-/
namespace Vtlean.Finitary
open MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integration by parts for actual coordinate derivatives, with all three
product-integrability conditions stated explicitly. -/
theorem integral_mul_coordinate_deriv_eq_neg
    (j : ι) (f g df dg : (ι → ℝ) → ℝ)
    (hf : ∀ x, HasDerivAt (fun t => f (Function.update x j t)) (df x) (x j))
    (hg : ∀ x, HasDerivAt (fun t => g (Function.update x j t)) (dg x) (x j))
    (hfdg : Integrable (fun x => f x * dg x))
    (hdfg : Integrable (fun x => df x * g x))
    (hfg : Integrable (fun x => f x * g x)) :
    (∫ x, f x * dg x) = -(∫ x, df x * g x) := by
  classical
  let : Unique {i : ι // i = j} :=
    { default := ⟨j, rfl⟩
      uniq := by rintro ⟨i, rfl⟩; rfl }
  let es := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i = j)
  let eu := MeasurableEquiv.piUnique (fun _ : {i : ι // i = j} => ℝ)
  let ep := eu.prodCongr (MeasurableEquiv.refl ({i : ι // i ≠ j} → ℝ))
  let e := es.trans ep
  have hsplit : MeasurePreserving es volume (volume.prod volume) := by
    convert!
      volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i = j)
      using 1
    congr 1
    change @Measure.pi {i : ι // i = j} (fun _ => ℝ) (Fintype.subtypeEq j) _ (fun _ => volume) =
      @Measure.pi {i : ι // i = j} (fun _ => ℝ) (Subtype.fintype (fun i => i = j)) _ (fun _ => volume)
    exact congrArg (fun h : Fintype {i : ι // i = j} =>
      @Measure.pi {i : ι // i = j} (fun _ => ℝ) h _ (fun _ => volume)) (Subsingleton.elim _ _)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    ((volume_preserving_piUnique (fun _ : {i : ι // i = j} => ℝ)).prod
      (MeasurePreserving.id volume)).comp
        hsplit
  have hsymm := he.symm e
  have heval (x : ι → ℝ) : e x = (x j, fun i : {i : ι // i ≠ j} => x i) := rfl
  have hupdate (t : ℝ) (y : {i : ι // i ≠ j} → ℝ) :
      e.symm (t, y) = Function.update (e.symm (0, y)) j t := by
    apply e.injective
    rw [e.apply_symm_apply, heval]
    apply Prod.ext
    · simp
    · funext i
      change y i = Function.update (e.symm (0, y)) j t i.val
      rw [Function.update_of_ne i.property]
      have hy := congrArg Prod.snd (e.apply_symm_apply (0, y))
      rw [heval] at hy
      exact (congrFun hy i).symm
  have hxj (t : ℝ) (y : {i : ι // i ≠ j} → ℝ) : e.symm (t, y) j = t := by
    have h := congrArg Prod.fst (e.apply_symm_apply (t, y))
    simpa only [heval] using h
  have hfdg' : Integrable (fun z => f (e.symm z) * dg (e.symm z)) (volume.prod volume) :=
    hsymm.integrable_comp_of_integrable hfdg
  have hdfg' : Integrable (fun z => df (e.symm z) * g (e.symm z)) (volume.prod volume) :=
    hsymm.integrable_comp_of_integrable hdfg
  have hfg' : Integrable (fun z => f (e.symm z) * g (e.symm z)) (volume.prod volume) :=
    hsymm.integrable_comp_of_integrable hfg
  rw [← hsymm.integral_comp' (fun x => f x * dg x),
    ← hsymm.integral_comp' (fun x => df x * g x),
    integral_prod_symm _ hfdg', integral_prod_symm _ hdfg', ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hfdg'.prod_left_ae, hdfg'.prod_left_ae, hfg'.prod_left_ae] with y h1 h2 h3
  have hf' (t : ℝ) : HasDerivAt (fun r => f (e.symm (r, y))) (df (e.symm (t, y))) t := by
    have h := hf (e.symm (t, y))
    rw [hxj] at h
    convert h using 1
    funext r
    rw [hupdate r y, hupdate t y, Function.update_idem]
  have hg' (t : ℝ) : HasDerivAt (fun r => g (e.symm (r, y))) (dg (e.symm (t, y))) t := by
    have h := hg (e.symm (t, y))
    rw [hxj] at h
    convert h using 1
    funext r
    rw [hupdate r y, hupdate t y, Function.update_idem]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hf' t) (fun t _ => hg' t) h1 h2 h3

end Vtlean.Finitary
