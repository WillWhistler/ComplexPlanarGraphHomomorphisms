module

public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteEnvLCongr

/-!
# The environment of an entry depends on the expansion only through its letters

For Lemmas 14.34 and 14.37, at the lifts of Lemma 14.24. The program of the environment of an
entry (`routeEnvInP`) reads the expansion through the letters of its words: the typed program and its slots, the
values of the decorations (the permutations of the outputs of the subterms, `outPC_congr`, the table of the
permutations of the words, `wordPermTable_congr`, the letters of the labels and the offsets of the lifts, the typing
table), and the two typed tables (the offsets of the inputs of the word nodes). So two expansions with the same
letters, with any letter programs, give one environment (`routeEnvInP_run_congr`): the environment at the kept table
of the island data is the environment at the table of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Parts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
include h

/-- The letter of a label depends on the expansion only through its letters. -/
theorem labelDefault_congr : labelDefault X = labelDefault X' := by
  funext P lab
  simp only [labelDefault, h]

/-- The offsets of the lifts of the variables depend on the expansion only through its letters. -/
theorem liftOffsets_congr (T : LiftedLetters RT R₀.letters H) (ws : WordProgram) :
    CExpr.liftOffsets T X ws = CExpr.liftOffsets T X' ws := by
  funext c
  induction c with
  | comp f g ihf ihg => simp only [CExpr.liftOffsets, ihf, ihg]
  | tensor f g ihf ihg => simp only [CExpr.liftOffsets, ihf, ihg, outLettersC_congr ws h g]
  | _ => rfl

/-- The offsets of the inputs of the word nodes depend on the expansion only through its letters. -/
theorem wordInOffsets_congr (T : LiftedLetters RT R₀.letters H) (ws : WordProgram) :
    wordInOffsets T X ws = wordInOffsets T X' ws := by
  funext c
  induction c with
  | comp f g ihf ihg => simp only [wordInOffsets, ihf, ihg]
  | tensor f g ihf ihg => simp only [wordInOffsets, ihf, ihg, outLettersC_congr ws h g]
  | table l s t => simp only [wordInOffsets, inLettersC_congr ws h (.table l s t)]
  | identity q => simp only [wordInOffsets, inLettersC_congr ws h (.identity q)]
  | cup q => simp only [wordInOffsets, inLettersC_congr ws h (.cup q)]
  | cap q => simp only [wordInOffsets, inLettersC_congr ws h (.cap q)]
  | _ => rfl

/-- The offsets of the outputs of the word nodes depend on the expansion only through its letters. -/
theorem wordLeftOffsets_congr (T : LiftedLetters RT R₀.letters H) (ws : WordProgram) :
    wordLeftOffsets T X ws = wordLeftOffsets T X' ws := by
  funext c
  induction c with
  | comp f g ihf ihg => simp only [wordLeftOffsets, ihf, ihg]
  | tensor f g ihf ihg => simp only [wordLeftOffsets, ihf, ihg, outLettersC_congr ws h g]
  | table l s t => simp only [wordLeftOffsets, outLettersC_congr ws h (.table l s t)]
  | identity q => simp only [wordLeftOffsets, outLettersC_congr ws h (.identity q)]
  | cup q => simp only [wordLeftOffsets, outLettersC_congr ws h (.cup q)]
  | cap q => simp only [wordLeftOffsets, outLettersC_congr ws h (.cap q)]
  | _ => rfl

variable [Fintype H]

/-- The typing table depends on the expansion only through its letters. -/
theorem typesTab_congr (T : LiftedLetters RT R₀.letters H) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) :
    typesTab T X st tw = typesTab T X' st tw := by
  have hA : typesAt T X st tw = typesAt T X' st tw := by
    funext table rows i nd u
    cases nd <;> simp only [typesAt, h]
  have hS : typesStep T X st tw = typesStep T X' st tw := by
    funext table rows x
    simp only [typesStep, typesRow, hA]
  funext P
  unfold typesTab
  rw [hS, wordPermTable_congr T h]

omit [Fintype H] in
/-- The start of a label in an environment of the typing table depends on the expansion only through its letters. -/
theorem envStart_congr : envStart (H := H) X = envStart X' := by
  funext env lab
  simp only [envStart, labelDefault_congr h]

end Parts

section Env

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
include h

omit [Fintype H] in
/-- The pairs of the group words at the leaves depend on the expansion only through its letters. -/
theorem tdPairs_congr : tdPairs act T X code = tdPairs act T X' code := by
  funext ws c y words
  simp only [tdPairs, outPC_congr ws T h]

omit [Fintype H] in
/-- The values of the group words at the leaves depend on the expansion only through its letters. -/
theorem routeWordVals_congr : routeWordVals code T X act = routeWordVals code T X' act := by
  funext ws c y words
  simp only [routeWordVals, outPC_congr ws T h]

/-- The twists of the typing table of an entry depend on the expansion only through its letters. -/
theorem routeEnvKappa_congr : routeEnvKappa code T X act = routeEnvKappa code T X' act := by
  funext ws c y S P marks i
  simp only [routeEnvKappa, tdTEnv, tdPairs_congr h T code act, wordPermTable_congr T h, labelDefault_congr h,
    liftOffsets_congr h T ws, envStart_congr h, typesTab_congr h T]

end Env

section Program

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : RT.Perms ↪ Fin d)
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
  {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB) {I : Type} (eI : BitEncoding I)
  (exprP : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions R₀) (entryInBits eI d) (sharedPositionsBits R₀))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece R₀))) (entryInBits eI d) (kPSB R₀))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (stripLP : Program ℕ Bool NB BB)

/-- The typed nodes with their selected letters depend on the expansion only through its letters, at any letter
programs. -/
theorem typedXsProgram_run_congr {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
    (letterP' : Program (ℕ × Bool) ℕ PB NB) (letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val)
    (xs : List (DecoNode × Option (EvenProg.Slot R₀ × EvenProg.Slot R₀))) :
    (typedXsProgram T hreaders X letterP letter_run tl tlP htl).run xs =
      (typedXsProgram T hreaders X' letterP' letter_run' tl tlP htl).run xs := by
  simp only [typedXsProgram, Program.comp_run, Program.fanout_run, wordPermTableProgram_run, wordPermTable_congr T h]

/-- **The environment of an entry depends on the expansion only through its letters** (Lemmas 14.34 and 14.37): two
expansions with the same letters, at any letter programs, give one environment of the entry, when the pieces at the
keys
of its two merged tables are pure. -/
theorem routeEnvInP_run_congr {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
    (letterP' : Program (ℕ × Bool) ℕ PB NB) (letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val)
    (hlo : ∀ a, loProgram.run a = X.letterOf a) (c₀ : CExpr RT.signature) (z : I × List (Fin d))
    (hqT : ∀ x ∈ moveOrigins (phiP.run z) (origTP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q)
    (hqI : ∀ x ∈ moveOrigins (phiP.run z) (origIP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP
        htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀).run
        z =
      (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X' letterP' letter_run' tl
        tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
        c₀).run z := by
  have hlo' : ∀ a, loProgram.run a = X'.letterOf a := fun a => (hlo a).trans (congrFun h a)
  rw [routeEnvInProgram_run, routeEnvInProgram_run, routeDecoValsProgram_run, routeDecoValsProgram_run, routeXsProgram_run (hlo := hlo),
    routeXsProgram_run (hlo := hlo'), routeOTabProgram_run (isLeaf := fun l => leafFlagP.run l) (hleaf := fun _ => rfl) (hq := hqT),
    routeOTabProgram_run (isLeaf := fun l => leafFlagP.run l) (hleaf := fun _ => rfl) (hq := hqT),
    routeITabProgram_run (hq := hqI), routeITabProgram_run (hq := hqI),
    typedXsProgram_run_congr T hreaders tl tlP htl h letterP letter_run letterP' letter_run',
    routeWordVals_congr h T code act,
    routeEnvKappa_congr h T code act, wordInOffsets_congr h T,
    wordLeftOffsets_congr h T, h]

end Program

end SymPlGH.Record.Direct
