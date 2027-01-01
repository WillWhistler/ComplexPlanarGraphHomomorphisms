module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRange
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource

/-!
# The factor of the right-shore fused letter on the dual wire letter is the unitary of the grade `N − 1` (Lemma 15.16)

Lemma 15.16 (the source `U = H / √q`; at the grade `N − 1` the conjugate source), Lemma 15.17.

At the normalised source of the cell, the factor `wirePieceA` of the fused letter of the right shore on the dual wire
letter is the unitary `srcMat D m` of the kept grade `m = N − 1`, read on the coordinates of the letter
(`RNatCell.wirePieceA_one_eq_srcMat`): the conjugation of the record is complex conjugation under the embedding, and
the source of the cell embeds as the normalised source.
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
  (Y : RNatCell S C finite) {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

/-- **The factor of the right-shore fused letter on the dual wire letter is the unitary of the grade `N − 1`**
(Lemma 15.16): `wirePieceA (U_L) 1 = srcMat D m` on the coordinates of the letter, for `m = N − 1`. -/
theorem wirePieceA_one_eq_srcMat (m : Charged.KeptGrade period) (hm : m.1 = period - 1) :
    X.wirePieceA R' E (cellSrcUL Y X) 1 = Matrix.of fun a b => srcMat D m a.1 b.1 := by
  ext a b
  have hc := (X.adjoinWireDatum_laws E false).conj_embedding
  simp only [ResolvedChargedData.wirePieceA, Matrix.of_apply]
  change X.L.complexEmbedding ((X.adjoinWireDatum E false).conj (cellSrcUL Y X a.1 b.1)) = _
  rw [hc]
  erw [cellSrcUL_emb]
  rw [srcMat_of_sub_one C hm]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
