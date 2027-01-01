module

public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The values of the group words and the twists of the typing table as programs (Section 14.10, Lemma 14.47;
Lemma 14.37)

From programs of the tokens and the word program of an expression, the text tuple, a list of group words, a decorated
program and start marks, the values of the group words at the leaves at their lifts (`wordValsP`, `wordValsP_getD`),
those values after the first `M` (`memberValsShiftP`, `memberValsShiftP_getD`: the members read at `off + M`) and the
first marked lifts of the typing table at the start readers of the marks and the twists of the group words
(`routeKappaP`, `routeKappaP_getD`: `routeKappaL`) are programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits gwBits)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (act : H → RT.Perms → RT.Perms) (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  {d : ℕ} (code : RT.Perms ↪ Fin d)
  {Z : Type} {eZ : BitEncoding Z} (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits))
  (wsP : Program Z WordProgram eZ (listBitEncoding wordNodeBits))
  (yP : Program Z (List (Fin d)) eZ (listBitEncoding (finBitEncoding d)))
  (wordsP : Program Z (List GroupWordNode) eZ (listBitEncoding gwBits))
  (pdP : Program Z DecoProgram eZ decoProgramBits)
  (marksProgram : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))

/-- The values of the group words at pairs, at the leaves at their lifts, as a program. -/
def wordPairsP : Program Z (List (RT.Perms × H)) eZ (listBitEncoding (tdPairBits RT H)) :=
  (pairValsProgram act).comp (((leafListProgram T code X letterP letter_run).comp ((tokP.fanout wsP).fanout yP)).fanout wordsP)

theorem wordPairsP_run (c : CExpr R₀.signature) (z : Z) (htok : tokP.run z = c.tokens) :
    (wordPairsP act T X letterP letter_run code tokP wsP yP wordsP).run z =
      tdPairs act T X code (wsP.run z) c (yP.run z) (wordsP.run z) := by
  simp only [wordPairsP, Program.comp_run, Program.fanout_run, htok, leafListProgram_run, pairValsProgram_run]
  rfl

/-- **The values of the group words at the leaves at their lifts**, as a program. -/
def wordValsP : Program Z (List RT.Perms) eZ (listBitEncoding (permsBits (R := RT))) :=
  (mapFramedList (projectFirst _ _)).comp (wordPairsP act T X letterP letter_run code tokP wsP yP wordsP)

/-- **The program reads the values of the group words**: the permutation part of the value of the group word `h` at
the leaves at their lifts. -/
theorem wordValsP_getD {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (c : CExpr R₀.signature) (z : Z) (htok : tokP.run z = c.tokens) (h : ℕ) :
    ((wordValsP act T X letterP letter_run code tokP wsP yP wordsP).run z).getD h 1 =
      (pairValue hact hmul (wordsP.run z) (liftLeaf T code (EvenProg.outPC T X (wsP.run z)) c (yP.run z)) h).left := by
  rw [wordValsP, Program.comp_run, mapFramedList_run, wordPairsP_run act T X letterP letter_run code tokP wsP yP
    wordsP c z htok]
  exact getD_map_fst_tdPairs act T X (wsP.run z) code hact hmul c (yP.run z) (wordsP.run z) h

/-- **The values of the group words after the first `M`**, as a program: the members read at `off + M`. -/
def memberValsShiftP (MP : Program Z ℕ eZ NB) : Program Z (List RT.Perms) eZ (listBitEncoding (permsBits (R := RT))) :=
  dropP MP (wordValsP act T X letterP letter_run code tokP wsP yP wordsP)

theorem memberValsShiftP_getD {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (MP : Program Z ℕ eZ NB) (c : CExpr R₀.signature) (z : Z) (htok : tokP.run z = c.tokens) (off : ℕ) :
    ((memberValsShiftP act T X letterP letter_run code tokP wsP yP wordsP MP).run z).getD off 1 =
      (pairValue hact hmul (wordsP.run z) (liftLeaf T code (EvenProg.outPC T X (wsP.run z)) c (yP.run z))
        (off + MP.run z)).left := by
  rw [memberValsShiftP, dropP_run, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_comm, wordValsP_getD act T X letterP letter_run code tokP wsP yP wordsP hact hmul c z htok]

/-- **The first marked lifts of the typing table** at the start readers of the marks and the twists of the group words,
as a program. -/
def routeKappaP : Program Z (List H) eZ (listBitEncoding (liftBits H)) :=
  let pairs := wordPairsP act T X letterP letter_run code tokP wsP yP wordsP
  let tws : Program Z (List H) eZ (listBitEncoding (liftBits H)) := (mapFramedList (projectSecond _ _)).comp pairs
  let sk : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB)) :=
    (mapFramedList (projectFirst _ _)).comp marksProgram
  let sv : Program Z (List (H × Fin R₀.letters)) eZ (listBitEncoding (startBits R₀ H)) :=
    (startReadersProgram X letterP).comp (((liftOffsetsProgram T X letterP letter_run).comp (tokP.fanout wsP)).fanout
      (marksProgram.fanout pdP))
  (kappaTabProgram T X letterP letter_run).comp (pdP.fanout (tws.fanout (sk.fanout sv)))

/-- **The program reads the first marked lifts of the typing table of the route** (`routeKappaL`). -/
theorem routeKappaP_getD (c : CExpr R₀.signature) (mk : StartMarks) (z : Z) (htok : tokP.run z = c.tokens)
    (hmk : marksProgram.run z = mk.1) (i : ℕ) :
    ((routeKappaP act T X letterP letter_run code tokP wsP yP wordsP pdP marksProgram).run z).getD i 1 =
      routeKappaL T X (wsP.run z) c mk (wordsP.run z) (pdP.run z) i := by
  have h := congrArg (fun l : List H => l.getD i 1)
    (show (routeKappaP act T X letterP letter_run code tokP wsP yP wordsP pdP marksProgram).run z =
      kappaList (typesTab T X (envStart X (tdTEnv act T X code (wsP.run z) c (yP.run z) (wordsP.run z) (pdP.run z) mk.1))
        (envTw (tdTEnv act T X code (wsP.run z) c (yP.run z) (wordsP.run z) (pdP.run z) mk.1)) (pdP.run z)) from by
      simp only [routeKappaP, Program.comp_run, Program.fanout_run, mapFramedList_run, htok, hmk,
        wordPairsP_run act T X letterP letter_run code tokP wsP yP wordsP c z htok, liftOffsetsProgram_run,
        startReadersProgram_run X letterP letter_run, kappaTabProgram_run]
      rfl)
  rw [h, envStart_tdTEnv, envTw_tdTEnv]
  rfl

end SymPlGH.Paper.Section14Record
