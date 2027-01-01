module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprInputsP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCopyLabP
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputLabelsProg
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels

/-!
# The parts of the private expression with its decorated program as programs (Section 14.10; Lemma 14.37)

The site of a word node of the evaluation expression in `D⁺` (`Record.privSiteMap`), with its offset, leaf and token, is
read off the word nodes of the two expressions with their tags (`privSiteP`, `privSiteP_run`). So the labels of the
fresh letters of the input references (`Record.privInLab`) are programs (`privInLabP`, `privInLabP_run`): the label
of the source letter at the leaf of the site, the letter `0` (`privIn0P`) or the letter after the left word of the
concatenation read by the transport (`privInYP`, `privInYP_run`). The decorated prefix of the walk
(`privDecoPrefix`) is printed by `privPrefixP`, the decorated program of the evaluation expression with the copies of
its leaf entries by `privP0LeafP`, and so the address read by an island entry (`Record.privCopyBase`) by
`privCopyBaseTP` on the record with a tuple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB WPB ifProgram ifProgram_run andP andP_run optCase optCase_run
  wordNodeCodeProgram wordNodeCodeProgram_run eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run tokensP
  tokensP_run ltP ltP_run)

/-! ## The site of a word node -/

section Site

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
  (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))

/-- **The site of a word node of the evaluation expression in `D⁺`**, its offset, leaf and token, as a program on the
word node and the record: the word node of `D⁺` with the same tag, none off the ordinary word nodes. -/
def privSiteP : Program (EX Record) (Option (ℕ × ℕ × CToken)) (EXB recordData) (optionBitEncoding wTB) :=
  let rr : Program (EX Record) Record (EXB recordData) recordData := projectSecond wTB recordData
  let off : Program (EX Record) ℕ (EXB recordData) NB := (projectFirst NB _).comp (projectFirst wTB recordData)
  let tx : Program ((ℕ × ℕ × CToken × CToken) × EX Record) Bool (prodBitEncoding WTTB (EXB recordData)) BB :=
    eqNatP ((projectFirst NB _).comp (projectFirst WTTB _)) (off.comp (projectSecond WTTB _))
  let τ : Program ((ℕ × ℕ × CToken × CToken) × EX Record) CToken (prodBitEncoding WTTB (EXB recordData))
      ctokenBits :=
    (projectSecond ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectFirst WTTB _)))
  let r1 : Program ((ℕ × ℕ × CToken × CToken) × EX Record) Record (prodBitEncoding WTTB (EXB recordData))
      recordData := rr.comp (projectSecond WTTB _)
  let ty : Program ((ℕ × ℕ × CToken × CToken) × ((ℕ × ℕ × CToken × CToken) × EX Record)) Bool
      (prodBitEncoding WTTB (prodBitEncoding WTTB (EXB recordData))) BB :=
    tokEqP ((projectSecond ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectFirst WTTB _)))) (τ.comp (projectSecond WTTB _))
  let y : Program ((ℕ × ℕ × CToken × CToken) × ((ℕ × ℕ × CToken × CToken) × EX Record)) (ℕ × ℕ × CToken × CToken)
      (prodBitEncoding WTTB (prodBitEncoding WTTB (EXB recordData))) WTTB := projectFirst WTTB _
  let yw : Program ((ℕ × ℕ × CToken × CToken) × ((ℕ × ℕ × CToken × CToken) × EX Record)) (ℕ × ℕ × CToken)
      (prodBitEncoding WTTB (prodBitEncoding WTTB (EXB recordData))) wTB :=
    ((projectFirst NB _).comp y).fanout (((projectFirst NB _).comp ((projectSecond NB _).comp y)).fanout
      ((projectFirst ctokenBits ctokenBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp y))))
  obindProgram (findP (privWT.comp rr) tx dfltWT) dfltWT
    (ifProgram (specNodeP.comp (((projectFirst NB _).comp τ).fanout r1)) (constant _ (optionBitEncoding wTB) none)
      (obindProgram (findP (pubWT.comp r1) ty dfltWT) dfltWT ((optionSome wTB).comp yw)))

theorem privSiteP_eq (w : ℕ × ℕ × CToken) (r : Record) :
    (privSiteP privWT pubWT).run (w, r) =
      ((privWT.run r).find? fun x => decide (x.1 = w.1)).bind fun x =>
        if Record.specNode r x.2.2.2.1 then none else
          ((pubWT.run r).find? fun y => y.2.2.2 == x.2.2.2).bind fun y => some (y.1, y.2.1, y.2.2.1) := by
  simp only [privSiteP, Program.comp_run, obindProgram_run, findP_run, projectFirst_run,
    projectSecond_run, eqNatP_run, ifProgram_run, Program.fanout_run, specNodeP_run, tokEqP_run, constant_run,
    optionSome_run]
  rfl

/-- **The program prints the site of a word node of the evaluation expression**, its offset, leaf and token, when the
word nodes of the two expressions with their tags are printed. -/
theorem privSiteP_run (r : Record) (hPv : privWT.run r = Record.privWordTags Cat Ev K starts r)
    (hPb : pubWT.run r = Record.pubWordTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (w : ℕ × ℕ × CToken) :
    (privSiteP privWT pubWT).run (w, r) =
      (Record.privSiteMap Cat Ev K starts r (w.1, 0, .select [])).map fun e' => (e'.1, e'.2.1, nodeTok e'.2.2) := by
  rw [privSiteP_eq, hPv, hPb]
  unfold Record.privSiteMap Record.privTagOf
  cases hx : (Record.privWordTags Cat Ev K starts r).find? (fun x => decide (x.1 = w.1)) with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Option.bind_some]
      by_cases hsp : Record.specNode r x.2.2.2.1 = true
      · simp [hsp]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases hy : (Record.pubWordTags Cat K r).find? (fun y => y.2.2.2 == x.2.2.2) with
        | none => rfl
        | some y =>
            obtain ⟨e', he', hget, h1, h2, h3⟩ := pubWordTags_node Cat K r hsQ (List.mem_of_find?_eq_some hy)
            simp only [Option.bind_some, hget, Option.map_some]
            rw [h1, h2, h3]

end Site

/-! ## The labels of the fresh letters -/

section InLab

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))
  (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB)

/-- The default word node with its token. -/
abbrev dfltW : ℕ × ℕ × CToken := (0, 0, (0, 0, (0, false), (0, false)))

/-- **The port of the table at a word node of the evaluation expression** (`Record.privInPort`), as a program on the
word node and the record, the evaluation expression printed by `evCP`. -/
def privInPortEXP (evCP : Program Record (CExpr P.R.signature) recordData compressBits) :
    Program (EX Record) ℕ (EXB recordData) NB :=
  optCase (findP ((wordToksP (tokensP.comp evCP)).comp (projectSecond wTB recordData))
      (eqNatP ((projectFirst NB _).comp (projectFirst wTB (EXB recordData)))
        ((projectFirst NB _).comp ((projectFirst wTB recordData).comp (projectSecond wTB (EXB recordData))))) dfltW)
    dfltW ((projectFirst NB BB).comp ((projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst wTB (EXB recordData))))))))
    (natProgram 0)

theorem privInPortEXP_run (evCP : Program Record (CExpr P.R.signature) recordData compressBits) (r : Record)
    (hev : evCP.run r = (Record.evalWith Cat Ev K starts r).2) (w : ℕ × ℕ × CToken) :
    (privInPortEXP evCP).run (w, r) = Record.privInPort Cat Ev K starts r w.1 := by
  unfold privInPortEXP Record.privInPort
  rw [optCase_run, findP_run]
  simp only [Program.comp_run, wordToksP_run, tokensP_run, hev, eqNatP_run, projectFirst_run, projectSecond_run]
  split
  · rename_i a heq
    have h' : List.find? (fun a => decide (a.1 = w.1))
        (wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0) = some a := heq
    simp [h', projectFirst_run, projectSecond_run]
  · rename_i heq
    have h' : List.find? (fun a => decide (a.1 = w.1))
        (wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0) = none := heq
    simp [h', natProgram_run]

/-- **The label of the fresh letter of a source letter of a word node of the evaluation expression**, as a program on
the word node and the record (`Record.privInLab`): at the letter `0` of a one-letter travelling word on a node that is
no letter, the label of the letter of its word in the decorated program printed by `PdP`, the evaluation expression
and program printed by `evCP` and `evWP`; otherwise the label of the source letter `kP` of the leaf of its site in
`D⁺`, its variable read by `vP`; `(0, 0)` off the sites. -/
def privInLabP (evCP : Program Record (CExpr P.R.signature) recordData compressBits)
    (evWP : Program Record WordProgram recordData WPB) (PdP : Program Record DecoProgram recordData decoProgramBits)
    (kP : Program (EX Record) ℕ (EXB recordData) NB) : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  let rP : Program (EX Record) Record (EXB recordData) recordData := projectSecond wTB recordData
  let oP : Program (EX (EX Record)) ℕ (EXB (EXB recordData)) NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram wTB))
  let src := srcLabEXP Cat tagCP withCP flLetterP rP oP (kP.comp (projectSecond wTB _))
  let sec : Program (EX Record) ℕ (EXB recordData) NB → Program (EX (EX Record)) ℕ (EXB (EXB recordData)) NB :=
    fun p => p.comp (projectSecond wTB _)
  let E : Program (EX Record) WordProgram (EXB recordData) WPB := evWP.comp rP
  let cg := wordNodeCodeProgram.comp (getDP (privInPortEXP evCP) E WordNode.empty)
  let xP : Program (EX Record) ℕ (EXB recordData) NB := (projectFirst NB NB).comp ((projectSecond NB _).comp cg)
  let cx := wordNodeCodeProgram.comp (getDP xP E WordNode.empty)
  let qP : Program (EX Record) ℕ (EXB recordData) NB := ifProgram (ltP xP ((n0P flLetterP).comp rP)) xP
    (ifProgram (isNatProgram ((projectFirst NB _).comp cx) 4) ((projectFirst NB NB).comp ((projectSecond NB _).comp cx))
      xP)
  let qc : Program (EX Record) ℕ (EXB recordData) NB :=
    (projectFirst NB _).comp (wordNodeCodeProgram.comp (getDP qP E WordNode.empty))
  let nP : Program (EX Record) ℕ (EXB recordData) NB := getDP xP (wordLensProgram.comp E) 0
  let nameL : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
    (projectFirst LabB (listBitEncoding NB)).comp ((projectSecond PB _).comp
      (decoLetterP (PdP.comp rP) xP (natProgram 0)))
  let oldL := (vP.comp (((projectFirst NB NB).comp src).fanout (rP.comp (projectSecond wTB _)))).fanout (natProgram 0)
  optCase (privSiteP privWT pubWT) dfltW
    (ifProgram (isNatProgram (sec kP) 0)
      (ifProgram (isNatProgram (sec ((projectFirst NB _).comp cg)) 3)
        (ifProgram (isNatProgram (sec nP) 1)
          (ifProgram (isNatProgram (sec qc) 1) oldL
            (ifProgram (isNatProgram (sec qc) 2) oldL (nameL.comp (projectSecond wTB _))))
          oldL)
        oldL)
      oldL)
    (constant _ LabB (0, 0))

set_option maxHeartbeats 1000000 in
/-- **The program prints the labels of the fresh letters** (`Record.privInLab`) at the letter printed by `kP`. -/
theorem privInLabP_run (varOf : ℕ → ℕ) (r : Record) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat r.program = flatD wl r.program) (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
    (hPv : privWT.run r = Record.privWordTags Cat Ev K starts r) (hPb : pubWT.run r = Record.pubWordTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hv : ∀ v, vP.run (v, r) = varOf v)
    (evCP : Program Record (CExpr P.R.signature) recordData compressBits)
    (evWP : Program Record WordProgram recordData WPB) (PdP : Program Record DecoProgram recordData decoProgramBits)
    (hev : evCP.run r = (Record.evalWith Cat Ev K starts r).2) (hew : evWP.run r = Record.evalProgram Cat Ev K r)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (kP : Program (EX Record) ℕ (EXB recordData) NB)
    (w : ℕ × ℕ × CToken) (o : ℕ) :
    (privInLabP Cat tagCP withCP flLetterP privWT pubWT vP evCP evWP PdP kP).run (w, r) =
      Record.privInLab Cat Ev wl K starts varOf r w.1 o (kP.run (w, r)) := by
  have hport := privInPortEXP_run Cat Ev K starts evCP r hev w
  unfold privInLabP Record.privInLab
  rw [optCase_run, privSiteP_run Cat Ev K starts privWT pubWT r hPv hPb hsQ w]
  cases Record.privSiteMap Cat Ev K starts r (w.1, 0, .select []) with
  | none => simp [constant_run]
  | some e' =>
      have hold : ((vP.comp (((projectFirst NB NB).comp (srcLabEXP Cat tagCP withCP flLetterP
          (projectSecond wTB recordData) ((projectFirst NB _).comp ((projectSecond NB _).comp (entProgram wTB)))
          (kP.comp (projectSecond wTB _)))).fanout ((projectSecond wTB recordData).comp (projectSecond wTB _)))).fanout
          (natProgram 0)).run ((e'.1, e'.2.1, nodeTok e'.2.2), (w, r)) =
          (varOf (Record.srcLab Cat K r e'.2.1 (kP.run (w, r))).1, 0) := by
        simp only [Program.fanout_run, Program.comp_run, projectSecond_run, projectFirst_run, natProgram_run]
        rw [srcLabEXP_run Cat wl K tagCP withCP flLetterP _ _ _ _ hfl hflat htag hwith]
        simp [hv, entProgram_run]
      simp only [Option.map_some, ifProgram_run, isNatProgram_run, Program.comp_run, projectSecond_run,
        projectFirst_run, getDP_run, wordNodeCodeProgram_run, wordLensProgram_run, word_length, hport, hew,
        decoLetterP_run, hPd, natProgram_run, hold, ltP_run, n0P_run Cat wl flLetterP r hfl hflat]
      split_ifs <;> (try simp only [decide_eq_true_eq, not_lt] at *) <;> (try (exfalso; omega)) <;> simp_all

/-- **The label of the fresh letter of the first source letter**, as a program. -/
abbrev privIn0P (evCP : Program Record (CExpr P.R.signature) recordData compressBits)
    (evWP : Program Record WordProgram recordData WPB) (PdP : Program Record DecoProgram recordData decoProgramBits) :
    Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  privInLabP Cat tagCP withCP flLetterP privWT pubWT vP evCP evWP PdP (natProgram 0)

/-- **The length of the left word of the concatenation at the port of a word node**, read in the word program
`ewP`, as a program. -/
def privLeftLenP (ewP : Program Record WordProgram recordData WPB) : Program (EX Record) ℕ (EXB recordData) NB :=
  let qn := (projectFirst NB BB).comp (exPort (eI := recordData))
  let cg := wordNodeCodeProgram.comp (getDP qn (inProgram ewP) WordNode.empty)
  getDP ((projectFirst NB NB).comp ((projectSecond NB _).comp cg)) (inProgram (wordLensProgram.comp ewP)) 0

theorem privLeftLenP_run (ewP : Program Record WordProgram recordData WPB) (w : ℕ × ℕ × CToken) (r : Record) (a b : ℕ)
    (h : (ewP.run r).getD w.2.2.2.2.1.1 .empty = .cat a b) :
    (privLeftLenP ewP).run (w, r) = ((ewP.run r).word a).length := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := w
  simp only at h
  simp only [privLeftLenP, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, inProgram_run, exPort, exTok,
    entProgram_run, wordNodeCodeProgram_run, wordLensProgram_run, h, Direct.wordNodeCode, word_length]

/-- **The label of the fresh letter of the source letter after the left word of the concatenation** read by a
transport, the word program read in `ewP`, as a program. -/
abbrev privInYP (evCP : Program Record (CExpr P.R.signature) recordData compressBits)
    (evWP : Program Record WordProgram recordData WPB) (PdP : Program Record DecoProgram recordData decoProgramBits)
    (ewP : Program Record WordProgram recordData WPB) : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  privInLabP Cat tagCP withCP flLetterP privWT pubWT vP evCP evWP PdP (privLeftLenP ewP)

end InLab

/-! ## The decorated prefix and the copies of the leaf entries -/

section Prefix

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ)
  (PdP : Program Record DecoProgram recordData decoProgramBits) (islP : Program Record WordProgram recordData WPB)

/-- **The decorated prefix of the walk**: the decorated program of `D⁺` at private variables and the words of the
island cores as plain nodes, as a program. -/
def privPrefixP : Program Record DecoProgram recordData decoProgramBits :=
  appP PdP (mapWithProgram islP (plainDecoP.comp (entProgram wordNodeBits)))

theorem privPrefixP_run (r : Record) (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r)
    (hisl : islP.run r = Record.privIsl Cat Ev K r) :
    (privPrefixP PdP islP).run r = privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r) := by
  unfold privPrefixP privDecoPrefix
  rw [appP_run, hPd, mapWithProgram_run, hisl]
  simp

/-- **The length of the decorated prefix of the walk**, as a program on the record with a tuple. -/
def privPrefixLenTP {Y : Type} {eY : BitEncoding Y} : Program (Record × Y) ℕ (prodBitEncoding recordData eY) NB :=
  (lengthProgram (privPrefixP PdP islP)).comp (projectFirst recordData eY)

theorem privPrefixLenTP_run {Y : Type} {eY : BitEncoding Y} (r : Record) (y : Y)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r) :
    (privPrefixLenTP PdP islP (eY := eY)).run (r, y) =
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length := by
  rw [privPrefixLenTP, Program.comp_run, projectFirst_run, lengthProgram_run,
    privPrefixP_run Cat Ev wl K varOf PdP islP r hPd hisl]

variable (slL dlL : ℕ → Bool) (cP : Program Record (CExpr P.R.signature) recordData compressBits)
  (labP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB) (wsP : Program Record WordProgram recordData WPB)
  (csP : Program Record (List (ℕ × Word)) recordData CsB)
  (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)

/-- **The decorated program of the evaluation expression with the copies of its leaf entries**, as a program. -/
def privP0LeafP : Program Record DecoProgram recordData decoProgramBits :=
  appP (privP0P cP labP PdP islP wsP) (copiesFromP csP (lengthProgram (privP0P cP labP PdP islP wsP)) clabP)

theorem privP0LeafP_run (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e)
    (hcs : csP.run r = Record.privCores Cat Ev K starts slL dlL r)
    (hclab : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r cw.1 k) :
    (privP0LeafP PdP islP cP labP wsP csP clabP).run r =
      Record.privP0 Cat Ev wl K starts varOf r ++ Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r := by
  have h0 := privP0P_run Cat Ev wl K starts varOf cP labP PdP islP wsP r hc hPd hisl hws hlab
  rw [privP0LeafP, appP_run, copiesFromP_run csP _ clabP r (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
    (by rw [hcs]; exact hclab), lengthProgram_run, h0, hcs]

variable (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB))

/-- **The address read by the island entry at an offset** (`Record.privCopyBase`), as a program on the offset and the
record with a tuple. -/
def privCopyBaseTP {Y : Type} {eY : BitEncoding Y} :
    Program (ℕ × (Record × Y)) ℕ (prodBitEncoding NB (prodBitEncoding recordData eY)) NB :=
  let rZ : Program (ℕ × (Record × Y)) Record (prodBitEncoding NB (prodBitEncoding recordData eY)) recordData :=
    (projectFirst recordData eY).comp (projectSecond NB _)
  privCopyBaseP (ssP.comp rZ) ((lengthProgram (privP0LeafP PdP islP cP labP wsP csP clabP)).comp rZ) (csP.comp rZ)
    ((lengthProgram (privP0P cP labP PdP islP wsP)).comp rZ) (entProgram NB)

theorem privCopyBaseTP_run {Y : Type} {eY : BitEncoding Y} (r : Record) (y : Y)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e)
    (hcs : csP.run r = Record.privCores Cat Ev K starts slL dlL r)
    (hclab : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r cw.1 k)
    (hss : ssP.run r = Record.privStripCores Cat Ev K starts slL r) (off : ℕ) :
    (privCopyBaseTP PdP islP cP labP wsP csP clabP ssP (eY := eY)).run (off, (r, y)) =
      Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off := by
  have h0 := privP0P_run Cat Ev wl K starts varOf cP labP PdP islP wsP r hc hPd hisl hws hlab
  have hL := privP0LeafP_run Cat Ev wl K starts varOf PdP islP slL dlL cP labP wsP csP clabP r hc hPd hisl hws hlab
    hcs hclab
  rw [privCopyBaseTP]
  exact privCopyBaseP_run _ _ _ _ (entProgram NB) Cat Ev wl K starts slL dlL varOf r (off, (r, y))
    (by simp [Program.comp_run, hss]) (by simp only [Program.comp_run, lengthProgram_run, projectFirst_run,
      projectSecond_run, hL]) (by simp [Program.comp_run, hcs])
    (by simp only [Program.comp_run, lengthProgram_run, projectFirst_run, projectSecond_run, h0])

end Prefix

end SymPlGH.Paper.Section14Record
