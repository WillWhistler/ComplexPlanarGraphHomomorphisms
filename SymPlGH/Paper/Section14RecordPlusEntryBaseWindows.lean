module

public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtx
public import SymPlGH.Even.Direct.Route.RouteAgreeWins
public import SymPlGH.Even.Direct.Typed.TypedCoreTokens

/-!
# The windows of the base of the walk on the expansion `D⁺` (Section 14.10, proof of Lemma 14.23)

The base program of the walk of an entry of `D⁺` (`plusBaseP`) holds the windows of the port words of the erased typed
decorated program of its input at its bound `K` (`plusBaseP_wins`), and the words of that erased typed program are
those of the typed word program of the erased decorated program (`plusBase_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase tdBaseBits
  decoSelBits)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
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
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

variable
  (vzP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (kappaP : Program (Ctx × List (Fin d)) (List H) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (liftBits H)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (turnsProgram insP : Program (Ctx × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))))
  (tvP ivProgram : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (leafFP : Program ℕ Bool NB BB)

/-- **The base of the walk on the expansion holds the windows of the erased typed decorated program of its input** at
the bound `K` of the base. -/
theorem plusBaseP_wins (z : Ctx × List (Fin d)) :
    ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP
        htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run z).2.1 =
      windowsOf K (eraseDecorated (typedDecoProgram T X.letterOf tl (exprDecoP.run z.1).2)) := by
  rw [plusBaseP_run]
  exact EvenProg.envBaseProgram_wins Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K _ _ _ _ _ _ _

omit [Fintype H] in
/-- **The words of the erased typed decorated program are those of the typed word program of the erased decorated
program.** -/
theorem plusBase_words [Fintype H] (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j : ℕ) :
    (eraseDecorated (typedDecoProgram T X.letterOf tl P)).word j =
      (typedProgram T X.letterOf tl (eraseDecorated P)).word j :=
  word_eraseDecorated_typed hmate hdual P j

end SymPlGH.Paper.Section14Record
