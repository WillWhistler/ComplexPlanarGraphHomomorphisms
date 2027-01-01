module

public import SymPlGH.Paper.Section17ChosenPeriod
public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.PrintedFirstB2S17b
public import SymPlGH.Paper.PrintedFirstB2S17c
public import SymPlGH.Paper.PrintedFirstB2S17e
public import SymPlGH.Paper.Section17HiddenStructureFull
public import SymPlGH.Paper.Section17EdgeFull
public import SymPlGH.Paper.Section17EntriesLemma

/-!
# Section 17 at the period `ℓ` of the standing hypotheses: Lemmas 17.2, 17.7 to 17.9, 17.16, 17.18 to 17.20, and
17.27 at the cut

The standing hypotheses of Section 17 fix a period `ℓ` of the choice, an even positive number with
`ξ_x^ℓ = h(a, a')^ℓ = 1` throughout, and an odd `r₀ < ℓ` at which some moment is not zero. The lift with the full
period `ℓ` (`OrdinaryLift.atFullPeriod`) keeps the presentation, the classes, the phases, the scalar and the core of
the lift and takes `ℓ` as its full period (`OrdinaryLift.atFullPeriod_period`): its degree classes are the residues
modulo `ℓ`, its line letters are the residues modulo `ℓ` with a direction, and its neutral terminals are those of
degree a multiple of `ℓ`. Each statement below is the statement of the paper for that lift, at the reference `r₀`
itself.

* `lemma_17_2_printed_at_period`: Lemma 17.2 (class tensors), the neutral terminals of degree a multiple of `ℓ` and
  the functions `g_{r,r'}` for odd `r, r' < ℓ`.
* `lemma_17_7_printed_at_period`, `lemma_17_8_printed_at_period`, `lemma_17_9_printed_at_period`: Lemmas 17.7 (the
  odd wire), 17.8 (translations by a moment) and 17.9 (vanishing; summands), with the degrees read modulo `ℓ` and the
  moment vectors of the line letters at `ℓ`.
* `lemma_17_16_printed_at_period`: Lemma 17.16 (the hidden structure), every clause, for the calculus of the problem
  at `ℓ`.
* `lemma_17_18_printed_at_period`, `lemma_17_19_printed_at_period`, `lemma_17_20_printed_at_period`: Lemmas 17.18,
  17.19 and 17.20 in both cases of Lemma 17.16(b), the plain case and the fermionic case.
* `lemma_17_27_printed_at_period_cut`: Lemma 17.27 (Entries) at every cut, on matrix summands and on Clifford
  summands, with the slot form of every array, the closed diagram a program on slots carried out on arcs, and for
  Clifford summands one sum of a quadratic phase over an affine space over `𝔽₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AtEllPrinted

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

/-- The full period of a lift is not zero. -/
local instance periodNeZeroAtEllPrinted {l r : ℕ} {D : Fin l → Fin r → ℂ} (L : PeriodicLift D) :
    NeZero L.period :=
  NeZero.of_pos L.period_pos

/-- A residue below `ℓ` lies below the full period of the lift with the full period `ℓ`. -/
theorem ref_lt_atFullPeriod {q : ℕ} {D : Fin q → Fin q → ℂ} {L : OrdinaryLift D} {ℓ : ℕ}
    {hℓ : L.toPeriodicLift.IsPeriod ℓ} {r : ℕ} (hr : r < ℓ) : r < (L.atFullPeriod hℓ).period := by
  rw [L.atFullPeriod_period hℓ]
  exact hr

/-! ### Lemmas 17.2, 17.7, 17.8 and 17.16 -/

section Sheet

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include hdiag scale in
/-- **Lemma 17.2 (class tensors) at the period `ℓ`**: the class tensors are closed under gluing, rotation,
reflection and complex conjugation, and for each number of legs they lie on finitely many lines; the value on twin
classes of a gadget all of whose terminals are neutral (of degree a multiple of `ℓ`) is a class tensor; and so are,
for every `j`, the diagonal matrix of `μ(2j)`, and for odd `r, r'` below `ℓ` the functions `g_{r,r'}`. -/
theorem lemma_17_2_printed_at_period :
    type_of% (SymPlGH.Paper.PartsPrinted.lemma_17_2_printed_core (L.atFullPeriod hℓ) hdiag scale) :=
  SymPlGH.Paper.PartsPrinted.lemma_17_2_printed_core (L.atFullPeriod hℓ) hdiag scale

/-- **Lemma 17.2 (class tensors).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_2_printed_at_period`. -/
alias _root_.SymPlGH.Paper.PartsPrinted.lemma_17_2_printed := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_2_printed_at_period

include hdiag scale frt hr₀ hrh₀ hW₀ in
/-- **Lemma 17.7 (the odd wire) at the period `ℓ`**, at the reference `r₀ < ℓ`, with the degrees of the legs read
modulo `ℓ`. -/
theorem lemma_17_7_printed_at_period :
    type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_7_printed_core (L.atFullPeriod hℓ) hdiag scale frt hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀) :=
  SymPlGH.Paper.PrintedFirstB2.lemma_17_7_printed_core (L.atFullPeriod hℓ) hdiag scale frt hr₀
    (ref_lt_atFullPeriod hrh₀) hW₀

/-- **Lemma 17.7 (the odd wire).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_7_printed_at_period`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB2.lemma_17_7_printed := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_7_printed_at_period

/-- **Lemma 17.8 (translations by a moment) at the period `ℓ`**, at the reference `r₀ < ℓ`, for the moment vectors
of the line letters at `ℓ` (the residues modulo `ℓ` with a direction). -/
theorem lemma_17_8_printed_at_period :
    type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed_core (L.atFullPeriod hℓ) hdiag scale frt (N := ℓ) hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀) :=
  SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed_core (L.atFullPeriod hℓ) hdiag scale frt (N := ℓ) hr₀
    (ref_lt_atFullPeriod hrh₀) hW₀

/-- **Lemma 17.8 (translations by a moment).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_8_printed_at_period`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_8_printed_at_period

/-- The palette data of the lift with the full period `ℓ` at the reference `r₀`. -/
def paletteDataAtEll : SymPlGH.Evaluation.Ordinary.Palette.PaletteData (L.atFullPeriod hℓ) where
  hdiag := hdiag
  scale := scale
  r₀ := r₀
  odd₀ := hr₀
  lt₀ := ref_lt_atFullPeriod hrh₀
  live₀ := hW₀
  frt := frt

/-- **Lemma 17.16 (the hidden structure) at the period `ℓ`**, every clause as printed, for the calculus of the
problem at `ℓ`: the palette with field lines on states and all runs of line letters at `ℓ` of trivial total
translation, at the reference `r₀ < ℓ`. There are code opening data, opened grades labelled by all the points and
symmetry inputs `Ssym` with (a), (b) with the simple wires, (HS1), and (c) with (HS2) and (HS3). -/
theorem lemma_17_16_printed_at_period :
    type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_16_printed_full
      (paletteDataAtEll L hdiag scale frt hℓ hr₀ hrh₀ hW₀)) :=
  SymPlGH.Paper.PrintedFirstB2.lemma_17_16_printed_full (paletteDataAtEll L hdiag scale frt hℓ hr₀ hrh₀ hW₀)

/-- **Lemma 17.16 (the hidden structure).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_16_printed_at_period`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB2.lemma_17_16_printed := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_16_printed_at_period

end Sheet

/-! ### Lemmas 17.9, 17.18, 17.19, 17.20 and 17.27 -/

section Presentation

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Lemma 17.9 (vanishing; summands) at the period `ℓ`**: if a moment vector of a vertex is zero, the value is
zero; and for every period `ℓ` of the choice and odd `r₀ < ℓ` with a nonzero moment, with the moment vectors of the
line letters at `ℓ`: if the composite of the translations of the moment vectors of the vertices is not the identity,
the value is zero, and otherwise the list can be emptied by runs, each of at most as many members as the group of
translations has elements and with translations composing to the identity. -/
theorem lemma_17_9_printed_at_period :
    (∀ {q : ℕ} (P : Presentation q) (T : SymPlGH.Paper.TwinnedHadamard P.denotation.table)
      (input : PlaneGraphInput) (h : input.val.Valid) (w : Fin input.val.vertices),
      (∀ a, T.moment a (SymPlGH.Paper.vertexDegree (input.val.toGraph h) w) = 0) → value P input = 0) ∧
    (∀ {q : ℕ} (P : Presentation q)
      (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
      (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
      (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.2 P (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
        (ref_lt_atFullPeriod hrh₀) hW₀)) :=
  ⟨SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.1, fun P Lf hdiag scale frt _ hℓ _ hr₀ hrh₀ hW₀ =>
    SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.2 P (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀⟩

/-- **Lemma 17.9 (vanishing; summands).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_9_printed_at_period`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_9_printed_at_period

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **Lemma 17.18 (the adjoint of `𝒜₀`) at the period `ℓ`, in both cases of Lemma 17.16(b)**, for the palette of the
calculus of the problem at `ℓ` and the reference `r₀`: in the plain case the coordinates of the plain case exist at
the cut of every plain opening datum, and in them the clauses (i)–(iv) hold at every face label; in the fermionic
case, at every braided cut fermion and every set of super points of the neutral sector, the shared data of the records
exist with the clauses (i)–(iv) at their fibres. -/
theorem lemma_17_18_printed_at_period :
    type_of% (SymPlGH.Paper.PlainCut.lemma_17_18_printed (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀) :=
  SymPlGH.Paper.PlainCut.lemma_17_18_printed (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (ref_lt_atFullPeriod hrh₀)
    hW₀

/-- **Lemma 17.18 (the adjoint of/ zeroalg).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_18_printed_at_period`. -/
alias _root_.SymPlGH.Paper.Section17AdjointCut.AtCut.adjoint_of_zero_algebra_at := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_18_printed_at_period

/-- **Lemma 17.19 (one summand size) at the period `ℓ`, in both cases of Lemma 17.16(b)**: in the plain case the
coordinates of the plain case exist at the cut of every plain opening datum, and in them the summands of `𝒜₀`, of one
dimension, are matrix algebras with a diagonal parity or Clifford summands, with the inner product `n Tr(x* y)`, and
the projection `Π` and the product restricted to its range are maps of the scalar calculus; in the fermionic case, at
every braided cut fermion and every set of super points, the shared data of the records with Lemma 17.19 at their
fibres. -/
theorem lemma_17_19_printed_at_period :
    type_of% (SymPlGH.Paper.PlainCut.lemma_17_19_printed (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀) :=
  SymPlGH.Paper.PlainCut.lemma_17_19_printed (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (ref_lt_atFullPeriod hrh₀)
    hW₀

/-- **Lemma 17.19 (one summand size).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_19_printed_at_period`. -/
alias _root_.SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_19_printed_at_period

/-- **Lemma 17.20 (the edge) at the period `ℓ`, in both cases of Lemma 17.16(b)**: in the plain case the coordinates
of the plain case exist at the cut of every plain opening datum, and in them, at every datum of the palette of the
record at the cut, every record field, every odd letter and every face label, the maps `φ` and `φ'` of the edge with
their parity, unit and signed reversal of products, the clause on the summands, `1 ⊗ φ` and `1 ⊗ φ'` in the calculus,
and the right action in the coordinates; in the fermionic case, at every braided cut fermion and every set of super
points, the shared data of the records with these clauses at their fibres. -/
theorem lemma_17_20_printed_at_period :
    type_of% (SymPlGH.Paper.PlainCut.sourceRight_offDiag_full (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
      (ref_lt_atFullPeriod hrh₀) hW₀) :=
  SymPlGH.Paper.PlainCut.sourceRight_offDiag_full (Lf.atFullPeriod hℓ) hdiag scale frt hr₀
    (ref_lt_atFullPeriod hrh₀) hW₀

/-- **Lemma 17.20 (the edge).** The printed statement: `SymPlGH.Paper.Section17AtEllPrinted.lemma_17_20_printed_at_period`. -/
alias _root_.SymPlGH.Evaluation.Ordinary.sourceRight_offDiag := SymPlGH.Paper.Section17AtEllPrinted.lemma_17_20_printed_at_period

/-- **Lemma 17.27 (Entries) at the period `ℓ`, at every cut**, for the palette of the calculus of the problem at `ℓ`
and the reference `r₀`: on matrix summands the face entries carry the data of the proof with its printed conclusions
(every array has slot form on the printed slots, pinned by the isometric frames of the gauge, and the closed diagram,
with the face labels of its regions, is a program on slots carried out on arcs); on Clifford summands they carry the
data of the proof for Clifford summands with its printed conclusions (slot form on the slots of the strands with their
bits, and the entry one sum of a quadratic phase over an affine space over `𝔽₂` times a program on slots carried out
on arcs). -/
theorem lemma_17_27_printed_at_period_cut
    (T : PhysTagsC (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (ref_lt_atFullPeriod hrh₀) hW₀)
    (I : CutRecordInputs T) :
    (I.μ = 1 → ∃ (E : FaceEntries P) (D : SymPlGH.Paper.Section17.EntriesInternals E), D.Printed) ∧
      (I.μ ≠ 1 → ∃ (E : FaceEntries P) (D : SymPlGH.Paper.Section17.EntriesInternalsQ E), D.Printed) :=
  SymPlGH.Paper.Section17.entries_printed_at_cut T I

end Presentation

end SymPlGH.Paper.Section17AtEllPrinted
