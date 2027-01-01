module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction

/-!
# The source and the wire coactions of the host of the cell (Lemma 15.17 and Theorem 15.20)

Section 15 (the source `U = H / √q` identifies `W = F(V)` with `F(V_(R,-1))`), Lemma 15.17 (the bundles have
actual half-passages through `V` and `V^v`, with the source identification; the reader and its adjoint are actual),
Theorem 15.20 (the entries lie in a number field).

At a cell with its square roots, a placement of new codes and a record of the charged datum on a frame resolution:

* `RNatCell.cellSrcUL`, `RNatCell.cellSrcUL_emb`: the normalised source `U = H / √q` read in the field of the record,
  `ι(t⁻¹ B a b)` for the root `t = √q` of the cell;
* `RNatCell.cellSrcU_hom`, `RNatCell.cellSrcU_dual_hom`: `U` is a map of the carriers of grade one of the family of
  the placement, and `Ū` of the carriers of grade `N − 1`;
* `RNatCell.cellWireCoactionActual`: the coactions of the readers of the two wire letters of the shore `false` are
  actual at the family placed by ranges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))

/-- **The normalised source read in the field of the record** (Section 15, Theorem 15.20): `ι(t⁻¹ B a b)` for the root
`t = √q` of the cell. -/
def cellSrcUL : Matrix (Fin q) (Fin q) X.L.K :=
  X.srcUReading (Classical.choose (Y.roots q le_rfl))

/-- **The reading of the normalised source at the cell has the normalised source as its complex image.** -/
theorem cellSrcUL_emb (i j : Fin q) :
    X.L.complexEmbedding (cellSrcUL Y X i j) = OddSupportPair.ShoreMatrices.srcU D i j :=
  X.emb_srcUReading (Classical.choose_spec (Y.roots q le_rfl)) i j

include Y Np in
/-- **The normalised source is a map of the carriers of grade one of the family of the placement** (Section 15,
Lemma 15.17). -/
theorem cellSrcU_hom (hper : 1 < period) :
    FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) (OddSupportPair.ShoreMatrices.srcU D) :=
  Np.frobSrcU_family Y.M hper

include Y Np in
/-- **The conjugate normalised source is a map of the carriers of grade `N − 1` of the family of the placement**
(Section 15, Lemma 15.17). -/
theorem cellSrcU_dual_hom (hper : 1 < period) :
    FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1))
      ((OddSupportPair.ShoreMatrices.srcU D).map star) :=
  Np.frobSrcU_dual_family Y.M hper

include Y in
/-- **The normalised source is unitary.** -/
theorem cellSrcU_unitary :
    (OddSupportPair.ShoreMatrices.srcU D)ᴴ * OddSupportPair.ShoreMatrices.srcU D = 1 ∧
      OddSupportPair.ShoreMatrices.srcU D * (OddSupportPair.ShoreMatrices.srcU D)ᴴ = 1 :=
  OddSupportPair.ShoreMatrices.srcU_unitary Y.M

/-- **The coactions of the readers of the two wire letters of the shore `false` are actual** at the family of the
placement placed by ranges (Lemma 15.17). -/
theorem cellWireCoactionActual :
    ∀ d : Degree period, d = ExpansionTable.pairDegV period false ∨ d = -ExpansionTable.pairDegV period false →
      (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).LetterCoactionActual
        (N.letterSort (Charged.chargeOf period (Charged.dletter period false d))) (Charged.dletter period false d)
        (S.rd (Charged.chargeOf period (Charged.dletter period false d))).proj :=
  Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false

end RNatCell

end SymPlGH.Evaluation.Odd.Record
