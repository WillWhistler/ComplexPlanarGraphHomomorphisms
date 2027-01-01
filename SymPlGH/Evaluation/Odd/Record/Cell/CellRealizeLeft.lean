module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassYOld
public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization at the record of the cell and the left tensor products with the extra words (Lemmas 15.17 and 13.19)

Lemma 15.17 (the realisation at the regular reference of the transported objects with their
passages), Lemmas 13.19 and 15.16 (the passage through a word is the passage of the frame through its
carrier).

* `wordPassAt_wireWord`: the passage of the datum with the wire through the extra word of a list of letters of the
  cell is the compressed passage of the regular frame through the carrier `V_l` of the extra word, on the coordinates
  of the base word.
* `chainK_pass_wireWord`: the chain of the old reference ties this passage to the passage of the old frame through
  the carrier of the base word (`frameChainOf_pass` with `RelPassYOld`, `relPassYOld_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.YB Notation.PcY

/-- **The passage of the datum with the wire through the extra word of a list of letters of the cell** is the
compressed passage of the regular frame through its carrier, on the coordinates of the base word. -/
theorem wordPassAt_wireWord (laws : (X.adjoinWireDatum E false).Laws) (l : List Bool) :
    RecordDatum.WordPassAt laws
      (R'.carrierPass ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y N R' X E l).symm)) (l.map (X.cellWireLetter R' E))
      (wireEquiv Y N R' X E l) := by
  unfold RecordDatum.WordPassAt
  funext a b
  obtain ⟨y, r⟩ := a
  obtain ⟨r', z⟩ := b
  refine (X.adjoinWire_wordPassage_tie R' E false laws _ y r r' z).trans ?_
  show R'.carrierPass _ (y, r) (r', z) =
    R'.carrierPass _ (wireEquiv Y N R' X E l y, r) (r', wireEquiv Y N R' X E l z)
  rw [FrobCodeFamily.Coords.FrameResolution.carrierPass_ofEquiv]
  simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    Equiv.symm_apply_apply]
  rfl

/-- **The tie of the chain of the old reference at the extra word** (Lemma 15.17): the compressed passage of the
regular frame through the carrier of the extra word after the chain is the chain after the passage of the old frame
through the carrier of the base word. -/
theorem chainK_pass_wireWord (l : List Bool) :
    R'.carrierPass ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y N R' X E l).symm) *
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K ⊗ₖ
          (1 : Matrix (wordTy (YB) (wireBase Y l)) (wordTy (YB) (wireBase Y l)) ℂ)) =
      ((1 : Matrix (wordTy (YB) (wireBase Y l)) (wordTy (YB) (wireBase Y l)) ℂ) ⊗ₖ
          (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) *
        S.outer.compPass (wordCar (PcY) (wireBase Y l)) Y.O.sort Y.O.res.ι :=
  FrameChain.frameChainOf_pass S.outer N.G N.mixed Cd Y.O R' (wordCar (PcY) (wireBase Y l))
    ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv
        (wireEquiv Y N R' X E l).symm) (relPassYOld_cell Y N R' X E l)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
