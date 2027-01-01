module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Even.EvenTableLetters
public import SymPlGH.Even.Direct.CodeCoordinates

/-!
# The field of the route

For the proof of Theorem 14.1: one fixed number field, stable under conjugation and containing every fixed constant
(Lemma 14.37), in which normalising factors such as `q^(1/2)` are read; and Lemma 14.34 (the root is chosen at the
regular reference).

The numbers fixed with the frame of the route are read in the field of the table. They are the entries of the frame
datum without letters at the root of the regular reference (`frameDatumAt`: the compressed product and unit, the slot
action, the root and the reading), the coordinates of the slot resolution and the slot idempotents (`frameValues`,
algebraic by `frameValues_algebraic`). The table of letters is built over an exact field containing any finite family
of algebraic numbers (`exists_routeField`). In the field of the table: a square root of `q`
(`EvenTableLetters.sqrtQ`, `EvenTableLetters.sqrtQ_sq`), a section of the complex embedding on its range
(`rangeSection`, `rangeSection_spec`), and the conjugation `starRingEnd`, read in `ℂ` as complex conjugation
(`EvenTableLetters.conj_emb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

namespace SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The frame datum rooted at `h` and read at `e`**: the datum without letters on the slot resolution. Its product,
unit, slot action, root and reading are those of the datum on any old letters rooted at `h` and read at `e`. -/
abbrev frameDatumAt (h e : Fin k → ℂ) : ComplexRecordData :=
  oldFrameDatumAt R 0 (fun x => x.elim0) (fun x => x.elim0) id (frameInputs k) (fun x => x.elim0) h e

/-- The indices of the numbers fixed with the frame: the entries of the frame datum, the coordinates of the slot
resolution and the slot idempotents. -/
abbrev FrameValueIdx (h e : Fin k → ℂ) : Type :=
  (frameDatumAt R h e).entries ⊕ (F.Tup sort × Fin k) ⊕ (Σ s : σ, Fin (F.slotCount sort s) × F.X s × Fin k)

/-- **The numbers fixed with the frame** (Theorem 14.1 and Lemma 14.37): the entries of the frame
datum rooted at `h` and
read
at `e`, the coordinates of the slot resolution and the slot idempotents. -/
def frameValues (h e : Fin k → ℂ) : FrameValueIdx R h e → ℂ
  | .inl z => z.1
  | .inr (.inl xi) => R.ι xi.1 xi.2
  | .inr (.inr ⟨s, i, x, t⟩) => slotIdem R s i x t

/-- **The numbers fixed with the frame are algebraic** (for Lemma 14.13) when the crossings, the coordinates of the slot
resolution, the root and the reading idempotent are. -/
theorem frameValues_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) {h e : Fin k → ℂ} (hh : ∀ i, IsAlgebraic ℚ (h i))
    (he : ∀ i, IsAlgebraic ℚ (e i)) : ∀ v, IsAlgebraic ℚ (frameValues R h e v)
  | .inl z => oldFrameDatumAt_entries_algebraic R 0 (fun x => x.elim0) (fun x => x.elim0) id (frameInputs k)
      (fun x => x.elim0) alg hι (fun a => a.elim0) (fun a => a.elim0) (fun c => c.elim0) (fun a => a.elim0)
      (fun a => a.elim0) h e hh he z.1 z.2
  | .inr (.inl xi) => hι xi.1 xi.2
  | .inr (.inr ⟨s, i, x, t⟩) => F.compSlotImage_algebraic alg R hι ⟨s, x⟩ (F.slotAt sort s i) t ()

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

/-- **A section of the complex embedding of an exact field on its range.** -/
def rangeSection (K : ExactFieldPresentation) (z : ℂ) : K.K := by
  classical
  exact if h : ∃ x, K.complexEmbedding x = z then h.choose else 0

/-- The range section of an embedded value embeds back to it. -/
theorem rangeSection_spec (K : ExactFieldPresentation) {z : ℂ} (hz : z ∈ Set.range K.complexEmbedding) :
    K.complexEmbedding (rangeSection K z) = z := by
  classical
  have hz' : ∃ x, K.complexEmbedding x = z := hz
  unfold rangeSection
  split
  · rename_i h
    exact h.choose_spec
  · exact absurd hz' ‹_›

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **The field of the route** (Theorem 14.1 and Lemma 14.37): the letters of the replay table over
an exact field over the
field of the datum that contains a given finite family of algebraic numbers. -/
theorem exists_routeField {V : Type} [Fintype V] (v : V → ℂ) (alg : ∀ i, IsAlgebraic ℚ (v i))
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ (E : EvenTableLetters D DL DR C) (ι : D.presentation.field.K →ₐ[ℚ] E.K.K),
      E.ι = ι.toRingHom ∧ ∀ i, v i ∈ Set.range E.K.complexEmbedding := by
  obtain ⟨F₀, lift, w, keep, wRead⟩ := exists_overfieldValues D.presentation.field v alg
  obtain ⟨E, old, old_read, hι⟩ := exists_evenTableLetters D DL DR C F₀ lift keep fixed
  exact ⟨E, old.comp lift, hι, fun i => ⟨old (w i), by rw [old_read, wRead]⟩⟩

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A square root of `q` in the field of the table** (for Lemma 14.13): the image of the copy scale of `q`, a
number of the field of the datum. -/
def sqrtQ (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) : E.K.K :=
  E.ι (fixed q le_rfl).choose

/-- The square of the square root of `q` is `q`. -/
theorem sqrtQ_sq (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) : E.sqrtQ fixed ^ 2 = (q : E.K.K) := by
  apply E.K.complexEmbedding.injective
  rw [map_pow, map_natCast, sqrtQ, E.ι_emb, (fixed q le_rfl).choose_spec, balancedCopyScale, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]

/-- **The conjugation of the field of the table is complex conjugation** (Theorem 14.1). -/
theorem conj_emb (x : E.K.K) :
    E.K.complexEmbedding (starRingEnd E.K.K x) = starRingEnd ℂ (E.K.complexEmbedding x) :=
  E.star_emb x

end EvenTableLetters

end SymPlGH.Record.Direct
