module

public import SymPlGH.Paper.Section14PlusDiscFamilyScansProgram
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# The symbolic parts of a composite of two nodes, as a program (Lemma 14.36)

The local tensor in the port of the first node followed by the construction (C1) of the second makes a disc of the
construction (C1) with a local tensor in its port (`sCompParts`): its port is the source of the local tensor, its
token carries the expressions of the local tensors of the local tensor and the length of the front of the
construction. On tokens this is a program (`compPartsTP`, `compPartsTP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run
  wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run ltP ltP_run)

variable {P : PlusData} {X : Type} {eX : BitEncoding X}

/-- Whether a token is a part, as a program. -/
def isAtomTokP : Program (DTok P) Bool (dtokBits P) BB := isNatProgram (projectFirst _ _) 9

/-- **The number of parts of a composite from its tokens**, as a program. -/
def countAtomsP (l : Program X (List (DTok P)) eX (dtoksBits P)) : Program X ℕ eX NB :=
  lengthProgram ((filterFramedList isAtomTokP).comp l)

theorem countAtomsP_run (l : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) (t : STerm P)
    (h : l.run x = Term.stoks t) : (countAtomsP l).run x = t.atoms := by
  simp only [countAtomsP, lengthProgram_run, Program.comp_run, filterFramedList_run, h]
  rw [← atoms_stoks t, List.countP_eq_length_filter]
  rfl

/-- The expression of a token of a local tensor, as a program on a token and an input. -/
def tokLocalP : Program (DTok P × X) (List (CExpr P.R.signature)) (prodBitEncoding (dtokBits P) eX)
    (listBitEncoding (compressBits (S := P.R.signature))) :=
  let t : Program (DTok P × X) (DTok P) _ (dtokBits P) := entProgram _
  let pc : Program (DTok P × X) (Option (SPiece P)) _ (optionBitEncoding (spieceBits P)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let fields : Program (SPiece P × (DTok P × X)) _ _ _ :=
    (injOutP _ SPiece.fields SPiece.fields_injective).comp (entProgram (spieceBits P))
  let none' : Program _ (List (CExpr P.R.signature)) _ (listBitEncoding compressBits) := constant _ _ []
  ifProgram (isNatProgram ((projectFirst _ _).comp t) 9)
    (optCase pc ⟨.local, none, [], []⟩
      (ifProgram (isNatProgram ((projectFirst _ _).comp fields) 0)
        (optCase ((projectFirst _ _).comp ((projectSecond _ _).comp fields)) (CExpr.identity (0, false))
          (singleProgram (entProgram _)) (constant _ _ []))
        (constant _ _ []))
      none')
    none'

theorem tokLocalP_run (t : DTok P) (x : X) : (tokLocalP (eX := eX)).run (t, x) = tokLocal t := by
  obtain ⟨tg, wsd, pc, lc, fl⟩ := t
  simp only [tokLocalP, tokLocal, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, optCase_run]
  by_cases h9 : tg = 9
  · subst h9
    rcases pc with _ | ⟨k, e, s, t⟩
    · simp
    · cases k <;> cases e <;> rfl
  · simp [h9]

/-- **The expressions of the local tensors of a composite from its tokens**, as a program. -/
def localsP (l : Program X (List (DTok P)) eX (dtoksBits P)) :
    Program X (List (CExpr P.R.signature)) eX (listBitEncoding (compressBits (S := P.R.signature))) :=
  flatMapWithProgram l tokLocalP

theorem localsP_run (l : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) (t : STerm P)
    (h : l.run x = Term.stoks t) : (localsP l).run x = sTermLocals t := by
  simp only [localsP, flatMapWithProgram_run, h, tokLocalP_run]
  exact locals_stoks t

/-! ## The composite -/

/-- No part, as a program. -/
def tokNoneP : Program X (TokParts P) eX (tokPartsBits P) := constant _ _ tokNone

/-- **The symbolic parts of a composite of two nodes, as tokens**: from the optional tokens of the local tensor in the
port of the first node and of the construction (C1) of the second. -/
def compPartsTP (lensP : Program X (List ℕ) eX LNB)
    (portT bodyT : Program X (Option (List (DTok P))) eX (optionBitEncoding (dtoksBits P))) :
    Program X (TokParts P) eX (tokPartsBits P) :=
  let I2 := prodBitEncoding (dtoksBits P) (prodBitEncoding (dtoksBits P) eX)
  let bP : Program (List (DTok P) × (List (DTok P) × X)) (List (DTok P)) I2 (dtoksBits P) := entProgram _
  let lP : Program (List (DTok P) × (List (DTok P) × X)) (List (DTok P)) I2 (dtoksBits P) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let lens2 : Program (List (DTok P) × (List (DTok P) × X)) (List ℕ) I2 LNB :=
    lensP.comp ((projectSecond _ _).comp (projectSecond _ _))
  let dt : Program (List (DTok P) × (List (DTok P) × X)) (List (DTok P)) I2 (dtoksBits P) :=
    Evaluation.Odd.Record.EvenProg.consP
      (sdtokP (constant _ NB 1) (singleProgram (srcTermP lP)) (constant _ _ none) (localsP lP) (blenP lens2 bP))
      (appP lP bP)
  let core : Program (List (DTok P) × (List (DTok P) × X)) (TokParts P) I2 (tokPartsBits P) :=
    ifProgram (ltP (natProgram 0) (countAtomsP lP))
      (((optionSome _).comp dt).fanout (((optionSome _).comp (bodyOneP dt)).fanout (constant _ _ none)))
      tokNoneP
  optCase portT [] (optCase (inProgram bodyT) [] core tokNoneP) tokNoneP

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The program prints the tokens of the symbolic parts of a composite of two nodes.** -/
theorem compPartsTP_run (lensP : Program X (List ℕ) eX LNB)
    (portT bodyT : Program X (Option (List (DTok P))) eX (optionBitEncoding (dtoksBits P))) (x : X)
    (hl : lensP.run x = wordLens (Cat.plusProgram ws)) (na nm : SNodeParts P)
    (hp : portT.run x = na.port.map (Term.stoks (P := P))) (hb : bodyT.run x = nm.body.map (Body.stoks Cat ws)) :
    (compPartsTP lensP portT bodyT).run x = (sCompParts na nm).toks Cat ws := by
  unfold compPartsTP sCompParts
  simp only [optCase_run, hp, inProgram_run, hb]
  rcases na.port with _ | l <;> rcases nm.body with _ | b
  · rfl
  · rfl
  · rfl
  simp only [Option.map_some, ifProgram_run, ltP_run, natProgram_run]
  rw [countAtomsP_run _ _ l (by simp)]
  by_cases h : 0 < l.atoms
  · simp only [h, decide_true, ↓reduceIte]
    have hdt : (Evaluation.Odd.Record.EvenProg.consP
        (sdtokP (constant _ NB 1) (singleProgram (srcTermP ((projectFirst _ _).comp (projectSecond _ _))))
          (constant _ _ none) (localsP ((projectFirst _ _).comp (projectSecond _ _)))
          (blenP (lensP.comp ((projectSecond _ _).comp (projectSecond _ _))) (entProgram _)))
        (appP ((projectFirst _ _).comp (projectSecond _ _)) (entProgram _))).run
          (Body.stoks Cat ws b, Term.stoks l, x) = Disc.stoks Cat ws (.local (l.src (sKinds (P := P))) (some l) b) := by
      simp only [Evaluation.Odd.Record.EvenProg.consP_run, sdtokP_run, constant_run, singleProgram_run, appP_run,
        Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
      rw [srcTermP_run _ _ l (by simp), localsP_run _ _ l (by simp),
        blenP_run _ _ _ Cat ws (by simp [hl]) b (by simp)]
      rfl
    simp only [Program.fanout_run, Program.comp_run, optionSome_run, constant_run, sDiscParts, SNodeParts.toks,
      Option.map_some, Option.map_none]
    rw [bodyOneP_run ws _ _ _ hdt, hdt]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

end SymPlGH.Paper.Section14Record
