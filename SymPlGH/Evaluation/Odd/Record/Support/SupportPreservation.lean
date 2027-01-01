module

public import SymPlGH.Problem.ScaledRecordFamily
public import SymPlGH.Evaluation.Odd.Overlap.Positive

/-!
# Supports preserved through the members of a closed family and through Gram kernels

Lemma 14.36 (in the proof of preservation the supports of the node and its fibres are supports of
members of `N_κ` read through labels that commute with `φ_κ`; the port trace and the
pinned doubled test), Lemma 12.1 (one Mal'tsev operation preserving the supports of all members) and Lemma 12.7
(positive tests).

This file holds the parts that do not depend on the calculus of the record (the untyped record of a datum or the record
with lifts of Section 14):

* `preserves_support_of_member`, `support_preserved_of_member`: an operation preserving the supports of the members of
  a closed family preserves the support of a scaled member, or of zero, and its pullback to a preserved domain through
  a map of labels that combines coordinatewise (`combineTuple`) with the operation;
* `GramKernel`: Gram operators of readings with a kernel and the trace identity between readings of one top label (the
  form of Lemma 12.7: the trace of the product of two Gram operators is the kernel times a fixed nonzero number);
  `gram_ne_zero_iff` (the port trace), `kern_ne_zero_iff_gram_eq` and `class_iff` (the pinned fibre, under the
  hypothesis of one nonzero value of the kernel on a top label, Lemma 15.21);
* `GramKernel.support_preserved`, `GramKernel.class_preserved`: the port trace support and the pinned fibres are
  preserved when the kernel vanishes exactly where a member of the family read through combining labels does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue positiveTest_iff)

/-- The coordinatewise combination of three tuples. -/
abbrev combineTuple {d n : ℕ} (op : Fin d → Fin d → Fin d → Fin d) (z₁ z₂ z₃ : Fin n → Fin d) : Fin n → Fin d :=
  fun i => op (z₁ i) (z₂ i) (z₃ i)

section Members

variable {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P) {op : Fin d → Fin d → Fin d → Fin d}

/-- **The support of a scaled member of a closed family, or of zero, is preserved** by an operation preserving the
supports of the members. -/
theorem preserves_support_of_member
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    {m : ℕ} {F : (Fin m → Fin d) → P.K} (hF : F = 0 ∨ F ∈ family.scaled.functions m) :
    PreservesRelation op (fun a => F a ≠ 0) := by
  rcases hF with rfl | ⟨c, hc, f, hf, rfl⟩
  · intro a _ _ ha
    exact absurd rfl ha
  · have key : ∀ a, (c • f) a ≠ 0 ↔ f a ≠ 0 := fun a => by
      simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]
    intro a₁ a₂ a₃ h₁ h₂ h₃
    exact (key _).2 (hfam m f hf _ _ _ ((key _).1 h₁) ((key _).1 h₂) ((key _).1 h₃))

/-- **The pullback of the support of a member through combining labels is preserved** (the preservation in the
proof of Lemma 14.36): on a preserved domain, through a map of labels that combines coordinatewise
with the operation. -/
theorem support_preserved_of_member
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    {m n : ℕ} {F : (Fin m → Fin d) → P.K} (hF : F = 0 ∨ F ∈ family.scaled.functions m)
    (D : (Fin n → Fin d) → Prop) (hD : PreservesRelation op D) (leg : (Fin n → Fin d) → Fin m → Fin d)
    (hleg : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
      leg (combineTuple op z₁ z₂ z₃) = combineTuple op (leg z₁) (leg z₂) (leg z₃)) :
    PreservesRelation op (fun z => D z ∧ F (leg z) ≠ 0) := by
  have hpres := preserves_support_of_member family hfam hF
  rintro z₁ z₂ z₃ ⟨d₁, r₁⟩ ⟨d₂, r₂⟩ ⟨d₃, r₃⟩
  refine ⟨hD _ _ _ d₁ d₂ d₃, ?_⟩
  change F (leg (combineTuple op z₁ z₂ z₃)) ≠ 0
  rw [hleg z₁ z₂ z₃ d₁ d₂ d₃]
  exact hpres _ _ _ r₁ r₂ r₃

end Members

/-! ## Gram kernels -/

/-- **A Gram kernel** (Lemmas 14.36 and 12.7, positive tests): Gram operators of the readings, a kernel with values in a
field embedded in `ℂ`, and the trace identity between readings of one top label: the trace of the product of two Gram
operators is the kernel times a fixed nonzero number. -/
structure GramKernel (K : Type) [Field K] (emb : K →+* ℂ) (X ι Top : Type) [Fintype ι] where
  gram : X → Matrix ι ι ℂ
  isGram : ∀ x, IsGram (gram x)
  top : X → Top
  kern : X → X → K
  scale : ℂ
  scale_ne : scale ≠ 0
  trace : ∀ μ lam, top lam = top μ → (gram lam * gram μ).trace = emb (kern μ lam) * scale

namespace GramKernel

variable {K : Type} [Field K] {emb : K →+* ℂ} {X ι Top : Type} [Fintype ι] (Gk : GramKernel K emb X ι Top)

/-- **The port trace** (Lemma 12.7): a reading has a nonzero Gram operator exactly when its kernel with itself is
nonzero. -/
theorem gram_ne_zero_iff (x : X) : Gk.gram x ≠ 0 ↔ Gk.kern x x ≠ 0 := by
  have e := Gk.trace x x rfl
  constructor
  · intro hne hk
    rw [hk, map_zero, zero_mul] at e
    exact (Gk.isGram x).trace_mul_self_ne_zero hne e
  · intro hk h0
    rw [h0, Matrix.zero_mul, Matrix.trace_zero] at e
    exact mul_ne_zero ((map_ne_zero emb).mpr hk) Gk.scale_ne e.symm

/-- A nonzero kernel at two readings of one top label has nonzero Gram operators at both. -/
theorem gram_ne_zero_of_kern {μ lam : X} (htop : Gk.top lam = Gk.top μ) (hk : Gk.kern μ lam ≠ 0) :
    Gk.gram lam ≠ 0 ∧ Gk.gram μ ≠ 0 := by
  have e := Gk.trace μ lam htop
  have hne : (Gk.gram lam * Gk.gram μ).trace ≠ 0 := by
    rw [e]
    exact mul_ne_zero ((map_ne_zero emb).mpr hk) Gk.scale_ne
  exact ⟨fun h0 => hne (by rw [h0, Matrix.zero_mul, Matrix.trace_zero]),
    fun h0 => hne (by rw [h0, Matrix.mul_zero, Matrix.trace_zero])⟩

/-- The traces of the Gram operators of one top label have one nonzero value when the kernel has (Lemma 15.21). -/
theorem oneNonzeroValue_trace (t : Top)
    (hR1 : OneNonzeroValue fun (a b : {x // Gk.top x = t}) => emb (Gk.kern b.1 a.1)) :
    OneNonzeroValue fun (a b : {x // Gk.top x = t}) => (Gk.gram a.1 * Gk.gram b.1).trace := by
  obtain ⟨c, hc⟩ := hR1
  refine ⟨c * Gk.scale, fun a b hab => ?_⟩
  have e := Gk.trace b.1 a.1 (a.2.trans b.2.symm)
  change (Gk.gram a.1 * Gk.gram b.1).trace ≠ 0 at hab
  change (Gk.gram a.1 * Gk.gram b.1).trace = c * Gk.scale
  rw [e] at hab ⊢
  have hk : emb (Gk.kern b.1 a.1) = c := hc a b (left_ne_zero_of_mul hab)
  rw [hk]

/-- **The kernel detects equal Gram operators** (for Lemma 12.7): on the readings of one top label, when the kernel
has one nonzero value, two readings with nonzero Gram operators have a nonzero kernel exactly when their Gram operators
are equal. -/
theorem kern_ne_zero_iff_gram_eq (t : Top)
    (hR1 : OneNonzeroValue fun (a b : {x // Gk.top x = t}) => emb (Gk.kern b.1 a.1))
    (z z' : {x // Gk.top x = t}) (hz : Gk.gram z.1 ≠ 0) (hz' : Gk.gram z'.1 ≠ 0) :
    Gk.kern z'.1 z.1 ≠ 0 ↔ Gk.gram z.1 = Gk.gram z'.1 := by
  have key := positiveTest_iff (M := fun a : {x // Gk.top x = t} => Gk.gram a.1) (fun a => Gk.isGram a.1)
    (Gk.oneNonzeroValue_trace t hR1) hz hz'
  have e := Gk.trace z'.1 z.1 (z.2.trans z'.2.symm)
  refine Iff.trans ?_ key
  constructor
  · intro h h0
    exact mul_ne_zero ((map_ne_zero emb).mpr h) Gk.scale_ne (e.symm.trans h0)
  · intro h h0
    apply h
    rw [e, h0, map_zero, zero_mul]

/-- **The pinned fibre** (Lemma 12.7: `E(., μ)`): on the top label of `μ`, a reading has a nonzero
Gram operator equal to
that of `μ` exactly when its kernel against `μ` is nonzero. -/
theorem class_iff {μ : X} (hR1 : OneNonzeroValue fun (a b : {x // Gk.top x = Gk.top μ}) => emb (Gk.kern b.1 a.1))
    {lam : X} (htop : Gk.top lam = Gk.top μ) :
    (Gk.gram lam ≠ 0 ∧ Gk.gram lam = Gk.gram μ) ↔ Gk.kern μ lam ≠ 0 := by
  constructor
  · rintro ⟨hne, heq⟩
    have hne₀ : Gk.gram μ ≠ 0 := heq ▸ hne
    exact (Gk.kern_ne_zero_iff_gram_eq (Gk.top μ) hR1 ⟨lam, htop⟩ ⟨μ, rfl⟩ hne hne₀).mpr heq
  · intro hk
    obtain ⟨hne, hne₀⟩ := Gk.gram_ne_zero_of_kern htop hk
    exact ⟨hne, (Gk.kern_ne_zero_iff_gram_eq (Gk.top μ) hR1 ⟨lam, htop⟩ ⟨μ, rfl⟩ hne hne₀).mp hk⟩

variable {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P) {op : Fin d → Fin d → Fin d → Fin d}

/-- **The pinned fibre of the kernel is preserved** (Lemma 12.7: `E(., λ_s)` lies in `Γ_κ`;
Lemmas 12.7 and 12.8): on the top label of a fixed reading `z₀` of a preserved domain, the readings whose Gram operator
is nonzero and equal to that at `z₀`, when the kernel against `z₀` vanishes exactly where a scaled member of the family,
or zero, read through labels that combine with the operation on that fibre, does, the fibre being preserved. -/
theorem class_preserved
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    {m n : ℕ} {F : (Fin m → Fin d) → P.K} (hF : F = 0 ∨ F ∈ family.scaled.functions m)
    (D : (Fin n → Fin d) → Prop) (lam : (Fin n → Fin d) → X) (z₀ : Fin n → Fin d)
    (hR1 : OneNonzeroValue fun (a b : {x // Gk.top x = Gk.top (lam z₀)}) => emb (Gk.kern b.1 a.1))
    (htop : PreservesRelation op (fun z => D z ∧ Gk.top (lam z) = Gk.top (lam z₀)))
    (leg : (Fin n → Fin d) → Fin m → Fin d)
    (hkern : ∀ z, D z → Gk.top (lam z) = Gk.top (lam z₀) → (Gk.kern (lam z₀) (lam z) ≠ 0 ↔ F (leg z) ≠ 0))
    (hleg : ∀ z₁ z₂ z₃, (D z₁ ∧ Gk.top (lam z₁) = Gk.top (lam z₀)) → (D z₂ ∧ Gk.top (lam z₂) = Gk.top (lam z₀)) →
      (D z₃ ∧ Gk.top (lam z₃) = Gk.top (lam z₀)) →
      leg (combineTuple op z₁ z₂ z₃) = combineTuple op (leg z₁) (leg z₂) (leg z₃)) :
    PreservesRelation op (fun z => (D z ∧ Gk.top (lam z) = Gk.top (lam z₀)) ∧
      Gk.gram (lam z) ≠ 0 ∧ Gk.gram (lam z) = Gk.gram (lam z₀)) := by
  have same : (fun z => (D z ∧ Gk.top (lam z) = Gk.top (lam z₀)) ∧
      Gk.gram (lam z) ≠ 0 ∧ Gk.gram (lam z) = Gk.gram (lam z₀)) =
      fun z => (D z ∧ Gk.top (lam z) = Gk.top (lam z₀)) ∧ F (leg z) ≠ 0 := by
    funext z
    apply propext
    constructor
    · rintro ⟨⟨hd, ht⟩, h⟩
      exact ⟨⟨hd, ht⟩, (hkern z hd ht).mp ((Gk.class_iff hR1 ht).mp h)⟩
    · rintro ⟨⟨hd, ht⟩, h⟩
      exact ⟨⟨hd, ht⟩, (Gk.class_iff hR1 ht).mpr ((hkern z hd ht).mpr h)⟩
  rw [same]
  exact support_preserved_of_member family hfam hF _ htop leg hleg

end GramKernel

end SymPlGH.Evaluation.Odd.Record
