/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import OAI.NumberTheory.SumRel

/-! # Vanishing on the upper half-plane and at infinity

* `ord z f`: ordinary analytic order.
* `LogQ n f`: polynomial in z with analytic coefficients in q vanishing to
  order ≥ n. In particular `LogQ 0` allows log growth. A periodic function
  of this sort descends holomorphically at q = 0 (with the same order bound).
* `Vanish v n f`: a unified notion at places v of ℍ ∪ {∞}. We work with
  scalar-valued functions. Pieces of an automorphic Wronskian can have log
  growth and need not be periodic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- Analytic order at an interior point. -/
def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z

section

variable {f g : ℍ → ℂ}

lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos

variable {z : ℍ}

lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]

lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)

lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z

lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add

lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)

lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n

lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => (ω)⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl

lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one

end

local notation "ι" => UpperHalfPlane.coe

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
