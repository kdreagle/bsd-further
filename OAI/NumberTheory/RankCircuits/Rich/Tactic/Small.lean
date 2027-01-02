/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Rich
public import OAI.NumberTheory.RankCircuits.Rich.Space

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_pred] Petit Boxed IsInternal IsPredicate
attribute [rich_pull] Petit.pull Boxed.pull IsInternal.comp
attribute [rich_legal] Petit.legal Boxed.legal IsInternal.legal IsPredicate.legal

universe u v w

variable {I : Obj}

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

@[rich 710] theorem Petit.knotted (h : Petit x) : Knotted x := h.small

@[rich 100] theorem Petit.of_knotted (s : Knotted x) (h : Legal x) : Petit x :=
  ⟨h,s⟩

attribute [rich 110] Legal.petit
end

/-- A petit family of internal data is boxed, given ALSO a kernel
condition on the family of objects. -/
@[rich 90] theorem Petit.boxed {D : I → Obj} {x : ∀ i, D i} (h : Petit x) (hd : Knotted D) :
    Boxed x := by
  have : Petit (fun i => ibox (x i)) := by rich
  exact this.internal

private theorem small_test {P : Probe} (B : P → Obj) (hb : IsInternal B)
    [∀ p, Testable (B p)] (r : I ⟶ᵢ P)
    (x : ∀ i, B (r i)) (h : Boxed x) : Knotted x := by
  have := hb.testable_extend
  apply (OnKernel.test (hb.pair_internal (isInternal_arr r) h)).mp
  intro i j e
  have he : (⟨r i, x i⟩ : Σ p, B p) = ⟨r j, x j⟩ := by
    rw [← hb.slot_pair (r i) (x i), ← hb.slot_pair (r j) (x j), e]
  exact (Sigma.mk.inj he).2

@[rich 705] theorem Boxed.knotted {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Knotted x := by
  obtain ⟨_,u,r,e⟩ := OnKernel.factor hd
  have t := h.family.comp (isInternal_arr u)
  have H : D = fun i => D (u (r i)) := funext fun i => (eq_of_heq (e i)).symm
  revert x
  rw [H]
  intro x hx
  exact small_test _ t r x hx

/-- Boxed implies petit when the object family is constant along a
small projection's kernel and the objects are testable. -/
@[rich 80] theorem Boxed.petit {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Petit x :=
  ⟨h.legal,h.knotted hd⟩

attribute [rich 800] Boxed.internal IsInternal.boxed
attribute [rich high] isInternal_const

@[rich] theorem IsInternal.id : IsInternal (fun i : I => i) := by is_internal
