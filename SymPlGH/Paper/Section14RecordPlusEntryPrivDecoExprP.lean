module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoLabels
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoEvalWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoStripsP

/-!
# The evaluation expression with its decorated program as a program (Section 14.10; Lemma 14.37)

A node of a word program is a plain decorated node by a program (`plainDecoP`). The decorated program of the
evaluation expression (`Record.privP0`) is printed from programs of its parts (`privP0P`, `privP0P_run`): the
decorated program of `D⁺`, the words of the island cores as plain nodes, and the leaves of their own of the word nodes
of the evaluation expression with their labels. Followed by the labelled copies of the leaf entries (`copiesFromP`)
and the strip nodes (`stripsFromP`) it is the decorated program with the copies (`Record.privP0C`; `privP0CP`,
`privP0CP_run`); the evaluation expression with it is `privExprDecoP` (`privExprDecoP_run`). The words of the island
cores are a program (`islWordsP`, `islWordsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run dCB wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run natProgram natProgram_run
  flatMapWithProgram flatMapWithProgram_run WPB lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run isNatProgram isNatProgram_run leP leP_run getDP getDP_run tokensP
  tokensP_run)

/-! ## Plain nodes -/

/-- The code of the plain decorated node of a node of a word program, as a program. -/
def plainCodeP : Program (WordNode ℕ ℕ) (ℕ × ℕ × ℕ × ℕ × Bool) wordNodeBits dCB :=
  let c := wordNodeCodeProgram
  let t : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB := (projectFirst NB _).comp c
  let a : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let b : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp c)
  (ifProgram (isNatProgram t 0) (natProgram 0) (ifProgram (leP t (natProgram 2)) (natProgram 1) (ifProgram (isNatProgram t 3) (natProgram 2) (natProgram 3)))).fanout
    (a.fanout ((ifProgram (isNatProgram t 3) b (natProgram 0)).fanout ((natProgram 0).fanout (isNatProgram t 2))))

theorem plainCodeP_run (w : WordNode ℕ ℕ) : plainCodeP.run w = decoNodeCode (plainDeco w) := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [plainCodeP, wordNodeCodeProgram_run, SymPlGH.Record.Direct.wordNodeCode, plainDeco, decoNodeCode,
      ifProgram_run, isNatProgram_run, leP_run, natProgram_run]

/-- **A node of a word program as a plain decorated node**, as a program. -/
def plainDecoP : Program (WordNode ℕ ℕ) DecoNode wordNodeBits decoNodeBits :=
  Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp plainCodeP) plainDeco fun w => by
    rw [Program.comp_run, encodeAsBits_run, plainCodeP_run]
    rfl

@[simp] theorem plainDecoP_run (w : WordNode ℕ ℕ) : plainDecoP.run w = plainDeco w := by
  simp [plainDecoP]

/-! ## Relabelled nodes -/

section Relabel

variable {I : Type} {eI : BitEncoding I} (vP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)

/-- The code of a decorated node with its label variable read by `vP`, as a program. -/
def relabelCodeProgram : Program (DecoNode × I) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding decoNodeBits eI) dCB :=
  let c : Program (DecoNode × I) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding decoNodeBits eI) dCB :=
    SymPlGH.Record.Direct.CompileProg.decoCodeProgram.comp (projectFirst decoNodeBits eI)
  let t : Program (DecoNode × I) ℕ (prodBitEncoding decoNodeBits eI) NB := (projectFirst NB _).comp c
  let x : Program (DecoNode × I) ℕ (prodBitEncoding decoNodeBits eI) NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let y : Program (DecoNode × I) ℕ (prodBitEncoding decoNodeBits eI) NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let zo : Program (DecoNode × I) (ℕ × Bool) (prodBitEncoding decoNodeBits eI) (prodBitEncoding NB BB) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  t.fanout (x.fanout ((ifProgram (isNatProgram t 1) (vP.comp (y.fanout (projectSecond decoNodeBits eI))) y).fanout zo))

theorem relabelCodeProgram_run (n : DecoNode) (i : I) :
    (relabelCodeProgram vP).run (n, i) = decoNodeCode (relabelDeco (fun p => (vP.run (p.1, i), p.2)) n) := by
  rcases n with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
    simp [relabelCodeProgram, decoNodeCode, relabelDeco, ifProgram_run, isNatProgram_run]

/-- **A decorated node with its label variable read by `vP`**, as a program. -/
def relabelDecoP : Program (DecoNode × I) DecoNode (prodBitEncoding decoNodeBits eI) decoNodeBits :=
  Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp (relabelCodeProgram vP))
    (fun z => relabelDeco (fun p => (vP.run (p.1, z.2), p.2)) z.1) fun z => by
      rw [Program.comp_run, encodeAsBits_run, relabelCodeProgram_run]
      rfl

@[simp] theorem relabelDecoP_run (n : DecoNode) (i : I) :
    (relabelDecoP vP).run (n, i) = relabelDeco (fun p => (vP.run (p.1, i), p.2)) n := by
  simp [relabelDecoP]

/-- **A decorated program with its label variables read by `vP`**, as a program. -/
def relabelProgP (PdP : Program I DecoProgram eI decoProgramBits) : Program I DecoProgram eI decoProgramBits :=
  mapWithProgram PdP (relabelDecoP vP)

theorem relabelProgP_run (PdP : Program I DecoProgram eI decoProgramBits) (i : I) :
    (relabelProgP vP PdP).run i = (PdP.run i).map (relabelDeco fun p => (vP.run (p.1, i), p.2)) := by
  simp [relabelProgP]

end Relabel

/-! ## The decorated program from its parts -/

section Parts

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ)
  (cP : Program Record (CExpr P.R.signature) recordData compressBits)
  (labP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)

/-- **The program prints the decorated program of `D⁺` at private variables** (`Record.privPlusDeco`), from a
program of the decorated program of `D⁺` and a program of `varOf`. -/
theorem relabelProgP_privPlusDeco (PdP : Program Record DecoProgram recordData decoProgramBits)
    (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (r : Record)
    (hPd : PdP.run r = Record.plusDecoProgram Cat wl K r) (hv : ∀ v, vP.run (v, r) = varOf v) :
    (relabelProgP vP PdP).run r = Record.privPlusDeco Cat wl K varOf r := by
  rw [relabelProgP_run, hPd]
  simp only [hv]
  rfl

/-- **The decorated program of the evaluation expression**, as a program from programs of its parts. -/
def privP0P (PdP : Program Record DecoProgram recordData decoProgramBits) (islP wsP : Program Record WordProgram recordData WPB) :
    Program Record DecoProgram recordData decoProgramBits :=
  appP (appP PdP (mapWithProgram islP (plainDecoP.comp (entProgram wordNodeBits)))) (wordExtrasP cP wsP labP)

/-- **The program prints the decorated program of the evaluation expression**, when its parts print the evaluation
expression, the decorated program of `D⁺`, the words of the island cores, the evaluation program and the labels of
the leaves of their own. -/
theorem privP0P_run (PdP : Program Record DecoProgram recordData decoProgramBits)
    (islP wsP : Program Record WordProgram recordData WPB) (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e) :
    (privP0P cP labP PdP islP wsP).run r = Record.privP0 Cat Ev wl K starts varOf r := by
  unfold privP0P Record.privP0 privDecoProgram privDecoPrefix
  rw [appP_run, appP_run, hPd, wordExtrasP_run cP wsP labP r _ (by rw [hc]; exact hlab), hc, hws]
  congr 2
  rw [mapWithProgram_run, hisl]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

variable (slL dlL : ℕ → Bool)

/-- **The decorated program of the evaluation expression with the copies of its island entries**, as a program from
programs of its parts and of the island entries with their words (`csP`) and the labels of the copies (`clabP`). -/
def privP0CP (PdP : Program Record DecoProgram recordData decoProgramBits)
    (islP wsP : Program Record WordProgram recordData WPB) (csP : Program Record (List (ℕ × Word)) recordData CsB)
    (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
    (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB)) :
    Program Record DecoProgram recordData decoProgramBits :=
  let pc := appP (privP0P cP labP PdP islP wsP) (copiesFromP csP (lengthProgram (privP0P cP labP PdP islP wsP)) clabP)
  appP pc (stripsFromP ssP (lengthProgram pc))

/-- **The program prints the decorated program of the evaluation expression with the copies**, when its parts print
the evaluation expression, the decorated program of `D⁺`, the words of the island cores, the evaluation program, the
labels of the leaves of their own, the island entries with their words and the labels of the copies. -/
theorem privP0CP_run (PdP : Program Record DecoProgram recordData decoProgramBits)
    (islP wsP : Program Record WordProgram recordData WPB) (csP : Program Record (List (ℕ × Word)) recordData CsB)
    (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
    (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB)) (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e)
    (hcs : csP.run r = Record.privCores Cat Ev K starts slL dlL r)
    (hclab : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r cw.1 k)
    (hss : ssP.run r = Record.privStripCores Cat Ev K starts slL r) :
    (privP0CP cP labP PdP islP wsP csP clabP ssP).run r =
      Record.privP0C Cat Ev wl K starts slL dlL varOf r := by
  have h0 := privP0P_run Cat Ev wl K starts varOf cP labP PdP islP wsP r hc hPd hisl hws hlab
  rw [privP0CP]
  simp only [appP_run, stripsFromP_run, lengthProgram_run, hss]
  rw [copiesFromP_run csP _ clabP r (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r) (by rw [hcs]; exact hclab),
    lengthProgram_run, h0, hcs]
  rfl

/-- **The evaluation expression with its decorated program with the copies**, as a program. -/
def privExprDecoP (PdP : Program Record DecoProgram recordData decoProgramBits)
    (islP wsP : Program Record WordProgram recordData WPB) (csP : Program Record (List (ℕ × Word)) recordData CsB)
    (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
    (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB)) :
    Program Record (CExpr P.R.signature × DecoProgram) recordData (prodBitEncoding compressBits decoProgramBits) :=
  cP.fanout (privP0CP cP labP PdP islP wsP csP clabP ssP)

theorem privExprDecoP_run (PdP : Program Record DecoProgram recordData decoProgramBits)
    (islP wsP : Program Record WordProgram recordData WPB) (csP : Program Record (List (ℕ × Word)) recordData CsB)
    (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
    (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB)) (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e)
    (hcs : csP.run r = Record.privCores Cat Ev K starts slL dlL r)
    (hclab : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r cw.1 k)
    (hss : ssP.run r = Record.privStripCores Cat Ev K starts slL r) :
    (privExprDecoP cP labP PdP islP wsP csP clabP ssP).run r =
      ((Record.evalWith Cat Ev K starts r).2,
        Record.privP0C Cat Ev wl K starts slL dlL varOf r) := by
  rw [privExprDecoP, Program.fanout_run, hc,
    privP0CP_run Cat Ev wl K starts varOf cP labP slL dlL PdP islP wsP csP clabP ssP r hc hPd
      hisl hws hlab hcs hclab hss]

end Parts

/-! ## The words of the island cores -/

section Isl

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (b : ℕ)

/-- **The words of the island cores of a record**, as a program. -/
def islWordsP : Program Record WordProgram recordData WPB :=
  flatMapWithProgram (enumProgram (exprsP (Program.identity recordData))) ((dWordsP CP EP KP dZP).comp (siteCtxP b KP))

theorem islWordsP_run (r : Record) (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r) :
    (islWordsP CP EP KP dZP b).run r = Record.privIsl Cat Ev K r := by
  have hflat : (islWordsP CP EP KP dZP b).run r =
      (r.exprs.mapIdx fun k e => nodeWordsAt Cat Ev K r.program (evalBase Cat Ev K r k) e).flatten := by
    rw [islWordsP, flatMapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run, List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < r.exprs.length := by simpa using h2
    rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx, Program.comp_run, siteCtxP_run]
    exact dWordsP_run CP EP KP dZP b r _ j hZ hj
  rw [hflat, Record.privIsl, evalProgram_eq_flatten, List.drop_left]

end Isl

/-! ## The word nodes of the two expressions with their tags -/

section Pairs

variable {I : Type} {eI : BitEncoding I} (T A : Program I (List CToken) eI TB)

/-- **The tokens with their tags**, as a program. -/
def pairsP : Program I (List (CToken × CToken)) eI (listBitEncoding (prodBitEncoding ctokenBits ctokenBits)) :=
  mapWithProgram (enumProgram T) (((projectSecond NB ctokenBits).comp (entProgram _)).fanout
    (getDP ((projectFirst NB ctokenBits).comp (entProgram _)) (inProgram A) (0, 0, (0, false), (0, false))))

theorem pairsP_run (i : I) (h : (A.run i).length = (T.run i).length) : (pairsP T A).run i = (T.run i).zip (A.run i) := by
  simp only [pairsP, mapWithProgram_run, enumProgram_run]
  apply List.ext_getElem (by simp [h])
  intro j h1 h2
  have hj : j < (A.run i).length := by
    have := h1
    simp only [List.length_map, List.length_mapIdx] at this
    omega
  simp [getDP_run, List.getD_eq_getElem _ _ hj, Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run,
    List.getElem?_eq_getElem hj]

end Pairs

section WT

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)

/-- **The word nodes of the evaluation expression with their tags are printed** from programs of its tokens and its
tags. -/
theorem privWordTags_run (cP : Program Record (CExpr P.R.signature) recordData compressBits)
    (tagsP : Program Record (List CToken) recordData TB) (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2)
    (htags : tagsP.run r = Record.privTags Cat Ev K (Record.runStarts Cat K r) r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (wordTagsP (pairsP (tokensP.comp cP) tagsP)).run r = Record.privWordTags Cat Ev K (Record.runStarts Cat K r) r := by
  obtain ⟨hok, -⟩ := privTags_tagOK Cat Ev K (Record.runStarts Cat K r) r hsP
  rw [wordTagsP_run, pairsP_run _ _ r (by rw [htags, Program.comp_run, tokensP_run, hc]; exact hok.1.symm),
    Program.comp_run, tokensP_run, hc, htags]
  rfl

/-- **The word nodes of `D⁺` with their tags are printed** from programs of its tokens and its tags. -/
theorem pubWordTags_run (dP : Program Record (CExpr P.R.signature) recordData compressBits)
    (tagsP : Program Record (List CToken) recordData TB) (r : Record)
    (hd : dP.run r = Record.plusD Cat K r) (htags : tagsP.run r = Record.pubTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (wordTagsP (pairsP (tokensP.comp dP) tagsP)).run r = Record.pubWordTags Cat K r := by
  obtain ⟨hok, -⟩ := pubTags_tagOK Cat K r hsQ
  rw [wordTagsP_run, pairsP_run _ _ r (by rw [htags, Program.comp_run, tokensP_run, hd]; exact hok.1.symm),
    Program.comp_run, tokensP_run, hd, htags]
  rfl

end WT

end SymPlGH.Paper.Section14Record
