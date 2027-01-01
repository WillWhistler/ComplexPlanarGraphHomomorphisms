module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadingsHom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeNatural
public import SymPlGH.Evaluation.Odd.Detectors.ColumnRules
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of a vector passed literally are passed literally (Section 15)

Lemma 15.16 (every full chain passes the unit literally; the anchors of the units and the seed), Section 15 (the
seed is an opening `I_K ⊗ w`).

* `cellTransport_of_openedTr`: the transport of a map with an opened transport is that matrix;
* `conjVector_natural`: **a map of the unit word into a word in the wire whose transport is the slot conjugate of that
  of a vector `v` on a cut `p`, isometric onto the cut and paired with a vector `s` fixed by the conjugation into the
  cut, is natural for the word passage of every lift of the cell when `s` is**: the conjugated cut is a whole-bank
  idempotent of the unit word, the conjugated range projection a whole-bank idempotent, and `WordNatural.of_range`
  applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section TransportConj

variable {𝒞 : Type*} [Category 𝒞] {K : Type} [Fintype K] [DecidableEq K] (ι : 𝒞 → Type) [∀ A, Fintype (ι A)]
  [∀ A, DecidableEq (ι A)] (dg : ∀ {A B : 𝒞}, (A ⟶ B) → (B ⟶ A))
  (τ : ∀ {A B : 𝒞}, (A ⟶ B) → Matrix (K × ι B) (K × ι A) ℂ)

end TransportConj

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY

/-- **The transport of a map with an opened transport is that matrix.** -/
theorem cellTransport_of_openedTr {U V : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ V}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y g X) : (CTY) g = X := by
  obtain ⟨hX, e⟩ := h
  have m := congrArg BimCat.mat e
  rw [Fine.mat_cmpHom_V] at m
  simp only [conjTranspose_one, one_kronecker_one, Matrix.mul_one] at m
  exact m.trans (Matrix.one_mul X)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
