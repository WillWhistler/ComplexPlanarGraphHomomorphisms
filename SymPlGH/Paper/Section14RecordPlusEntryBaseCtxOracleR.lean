module

public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtx
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle

/-!
# The oracle table of the base of the walk on the expansion `D⁺` with read caps (Section 14.10, proof of Lemma 14.23)

On the datum of the expansion, the oracle table of the turn slots of the base program of the walk (`plusBaseP`) holds
the oracle of the walk on the expansion with read caps (`plusOracleR`) at every offset (`otAt_plusBasePR`): the oracle over the word
program of the decorated program `P₀` of the input, at its expression, the listed oracle and its member values given by
the programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits lsBits)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

variable {RT : RecordDatum (routeLetters X).K} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (G : Type) [Group G] [Fintype G]
  {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trFbP : Program (Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)
  (TL : LiftedLetters RT (plusRD X R ex).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusRD X R ex).readerCount a)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((plusX X R ex).letterOf x).val)
  (tl : Letter → G → Letter) (tlP : Program (Letter × G) Letter (prodBitEncoding PB (liftBits G)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : G → RT.Perms → RT.Perms)
  (slot0 : (a : Fin (plusRD X R ex).letters) → Fin ((plusRD X R ex).readerCount a))
  (loProgram : Program Letter (Fin (plusRD X R ex).letters) letterBits (finBitEncoding (plusRD X R ex).letters))
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr (plusRD X R ex).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (vzP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (permsBits (R := RT))))
  (kappaP : Program (Ctx × List (Fin d)) (List G) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (liftBits G)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (turnsProgram insP : Program (Ctx × List (Fin d)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
  (tvP ivProgram : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (permsBits (R := RT))))
  (leafFP : Program ℕ Bool NB BB)

/-- **The oracle table of the turn slots of the base of the walk on the expansion holds the oracle of the walk at
every offset** (`plusOracleR`, over the word program of the decorated program of the input, at its expression), when
the base flags no leaf, the letters of the oracle table fit the word nodes, the table entries read in their runs, and
every table node refers to one letter. -/
theorem otAt_plusBasePR
    (hmate : ∀ y, TL.σ ((plusX X R ex).letterOf (dualLetter y)) = (TL.σ ((plusX X R ex).letterOf y))⁻¹)
    (htab : ∀ l u v e, plusTableT X R ex l u v = some e → ReadsInRunAt TL e) (z : Ctx × List (Fin d))
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1 =
      some (E, ps))
    (hlet : WordNodesFit TL (plusX X R ex) (eraseDecorated (exprDecoP.run z.1).2) (fun _ J off =>
      NodeLetterFit (plusX X R ex) (eraseDecorated (exprDecoP.run z.1).2)
        (turnCoords (plusX X R ex) (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
          ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K))) (eraseDecorated (exprDecoP.run z.1).2))
        (turnsProgram.run z) (exprDecoP.run z.1).2 J off) 1 (exprDecoP.run z.1).1 0)
    (hone : WordNodesFit TL (plusX X R ex) (eraseDecorated (exprDecoP.run z.1).2) (fun _ J off => ∀ l s t,
      J = .table l s t → RefsOneLetter (exprDecoP.run z.1).2 (((turnsProgram.run z).lookup off).getD (.lit []))) 1
        (exprDecoP.run z.1).1 0) (hleafF : ∀ l, leafFP.run l = false) (off : ℕ) :
    EvenProg.otAt ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K TL
        hreaders₀ (plusX X R ex) letterP letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram
        insP tvP ivProgram leafFP).run z).2.2.1 off =
      (plusOracleR X R ex TL hreaders₀ (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).2 (turnsProgram.run z)
        (fun k => (tvP.run z).getD k 1) (exprDecoP.run z.1).1 off).tokens := by
  rw [plusBaseP_turns, show (fun l => leafFP.run l) = fun _ => false from funext hleafF]
  exact otAt_plusOracleR X R ex TL hreaders₀ _ _ _ _ _ hmate htab hE hlet hone off

end SymPlGH.Paper.Section14Record
