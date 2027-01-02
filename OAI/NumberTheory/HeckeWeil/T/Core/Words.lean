/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Fold
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Polynomially many word types
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (scaleBot)
open Filter

lemma nsmul_bot {n : ℕ} (h : 0 < n) : n • (⊥ : WithBot ℝ) = ⊥ := by
  cases n with
  | zero => simp at h
  | succ n => rw [succ_nsmul, WithBot.add_bot]

lemma nsmul_eq_scaleBot {n : ℕ} (h : 0 < n) (x : WithBot ℝ) :
    n • x = scaleBot n x := by
  induction x with
  | bot => exact nsmul_bot h
  | coe x => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ← WithBot.coe_nsmul, nsmul_eq_mul]

/-- Formal letter counts. -/
abbrev Counts (I : Type) (n : ℕ) := I → Fin (n + 1)

lemma slowCounts (I : Type) [Finite I] (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, c * Real.log (Nat.card (Counts I n)) ≤ n * ε := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_bits_types I
    (show 0 < ε / ((|c| + 1) * Real.log 2) by positivity)] with n hn
  apply (mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c])
    (log_natCard_nonneg _)).trans
  rw [bits, Real.logb, div_le_iff₀ hp] at hn
  refine (mul_le_mul_of_nonneg_left hn (show 0 ≤ |c| + 1 by positivity)).trans ?_
  apply le_of_eq; field_simp

variable {I : Type} {n : ℕ}
variable {K X : Type} [Field K]

/-- Word tensor. -/
abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun i => T (f i))

variable [Fintype I]

lemma sum_word (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f : Fin n → I, word T f := by
  ext
  simp [word, tpow, Fintype.prod_sum]

end OAI.NumberTheory.HeckeWeil.T
