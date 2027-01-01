module

public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtx
public import SymPlGH.Even.Direct.Route.RouteOracleExt

/-!
# The oracle tables of the base of the walk on the expansion `D⁺` with a table and a rail (Section 14.10, proof of
Lemma 14.23)

On the expansion of `D⁺` with a table `tbl` and a rail `rail`, the oracle table of the turn slots of the base program of
the walk (`plusBaseP`), the leaves flagged by its leaf program, holds the oracle of the base of the route at that
expansion (`routeOracleExt`) at every offset (`otAt_plusBaseP_routeOracle`), when the entries of `tbl` off the leaves
read one run, the leaves read their leaf lifts, and the turn slots fit the word nodes; and the table of the inputs holds
the typed term of the listed inputs (`mixSel`) at every offset (`otAt_plusBaseP_inputs`).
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
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option quotPrecheck false
set_option hygiene false

/-- The expansion of `D⁺` with the table `tbl` and the rail `rail`. -/
local notation "𝐗" => EvenDatumCore.routeExpansion (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) rail tbl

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
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((EvenDatumCore.routeExpansion (plusCore X R ex)
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) rail tbl).letterOf x).val)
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

/-- **The oracle table of the turn slots of the base of the walk on the expansion with a table and a rail holds the
oracle of the base of the route at every offset** (`routeOracleExt`, over the word program of the decorated program of
the input, at its expression, the leaves flagged by `leafFP`), when no leaf is a strip, the entries of the table off the
leaves read one run and the leaves read their leaf lifts, the letters of the oracle table fit the word nodes, and every
table node off the strips refers to one letter. -/
theorem otAt_plusBaseP_routeOracle (stripL : ℕ → Bool) (hleaf : ∀ l, leafFP.run l = true → stripL l = false)
    (hmate : ∀ y, TL.σ (𝐗.letterOf (dualLetter y)) = (TL.σ (𝐗.letterOf y))⁻¹)
    (htab : ∀ l u v e, tbl l u v = some e →
      (leafFP.run l = false → ReadsInRunAt TL e) ∧ (leafFP.run l = true → ∃ Z, LeafReads TL 𝐗.letterOf e Z))
    (z : Ctx × List (Fin d)) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1 = some (E, ps))
    (hlet : WordNodesFit TL 𝐗 (eraseDecorated (exprDecoP.run z.1).2) (fun _ J off =>
      NodeLetterFit 𝐗 (eraseDecorated (exprDecoP.run z.1).2)
        (turnCoords 𝐗 (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
          ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K))) (eraseDecorated (exprDecoP.run z.1).2))
        (turnsProgram.run z) (exprDecoP.run z.1).2 J off) 1 (exprDecoP.run z.1).1 0)
    (hone : WordNodesFit TL 𝐗 (eraseDecorated (exprDecoP.run z.1).2) (fun _ J off => ∀ l s t,
      J = .table l s t → stripL l = false →
        RefsOneLetter (exprDecoP.run z.1).2 (((turnsProgram.run z).lookup off).getD (.lit []))) 1
        (exprDecoP.run z.1).1 0) (off : ℕ) :
    EvenProg.otAt ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K TL
        hreaders₀ 𝐗 letterP letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram
        insP tvP ivProgram leafFP).run z).2.2.1 off =
      (routeOracleExt (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) rail tbl
        TL hreaders₀ (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).2 (turnsProgram.run z)
        (fun k => (tvP.run z).getD k 1) (fun l => leafFP.run l) (exprDecoP.run z.1).1 off).tokens := by
  rw [plusBaseP_turns]
  exact otAt_routeOracleExt (plusCore X R ex) _ _ rail tbl TL hreaders₀ _ _ _ _ _ _ stripL hleaf hmate htab hE hlet
    hone off

/-- **The oracle table of the inputs of the base of the walk holds the typed term of the listed inputs at every
offset** (`mixSel`, at the lifts of the inputs of the word nodes). -/
theorem otAt_plusBaseP_inputs (z : Ctx × List (Fin d)) (off : ℕ) :
    EvenProg.otAt ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K TL
        hreaders₀ 𝐗 letterP letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram
        insP tvP ivProgram leafFP).run z).2.2.2 off =
      (mixSel TL 𝐗.letterOf hreaders₀ (exprDecoP.run z.1).2
        ((insP.run z).map fun p => (p.1, p.2.map fun k => (ivProgram.run z).getD k 1))
        (wordInOffsets TL 𝐗 (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1) [] off).tokens := by
  rw [plusBaseP_inputs]
  exact otAt_tdOTabMix_mixSel TL _ hreaders₀ _ _ _ _ off

end SymPlGH.Paper.Section14Record
