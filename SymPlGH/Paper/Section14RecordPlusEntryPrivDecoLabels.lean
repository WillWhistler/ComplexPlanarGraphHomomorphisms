module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTagProgs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoRecord
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRefP
public import SymPlGH.Paper.Section14RecordPlusDecoRunMainR

/-!
# The labels of the leaves of their own of the evaluation expression as a program (Section 14.10; Lemma 14.37)

The word nodes of a list of tokens with their tags are a program (`wordTagsP`, from their closed form
`wordTagsFrom_eq`). The first entry of a list passing a test is a program (`findP`). So the site map of the evaluation
expression and the labels of its leaves of their own (`Record.privExtraLab`) are computed by a program from the tokens
and the tags of the two expressions (`privLabP`, `privLabP_run`): the label of the start found for the word node of
`D⁺` with the same tag, `(0, 0)` off the ordinary word nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run natProgram natProgram_run
  flatMapWithProgram flatMapWithProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run leP leP_run andBP andBP_run orBP
  orBP_run notP notP_run isNatProgram isNatProgram_run)

/-! ## The word nodes with their tags in closed form -/

theorem wordTagsFrom_eq : ∀ (ps : List (CToken × CToken)) (off o : ℕ),
    wordTagsFrom ps off o = (ps.mapIdx fun j q => (j, q)).flatMap fun p =>
      if isWordTok p.2.1 then [(off + ((ps.take p.1).map Prod.fst).countP isWordTok,
        o + ((ps.take p.1).map Prod.fst).countP isLeafTok, p.2.1, p.2.2)] else []
  | [], _, _ => rfl
  | (t, a) :: ps, off, o => by
      rw [wordTagsFrom, wordTagsFrom_eq ps, List.mapIdx_cons, List.flatMap_cons]
      refine congrArg₂ (· ++ ·) (by simp) ?_
      rw [flatMap_mapIdx_pair, List.flatMap_def, map_mapIdx']
      congr 1
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_mapIdx, List.take_succ_cons, List.map_cons, List.countP_cons]
        have hj : j < ps.length := by simpa using h1
        by_cases hw : isWordTok ps[j].1 <;> by_cases ht : isWordTok t <;> by_cases hl : isLeafTok t <;>
          simp [hw, ht, hl] <;> omega

section Prog

variable {I : Type} {eI : BitEncoding I}
  (ps : Program I (List (CToken × CToken)) eI (listBitEncoding (prodBitEncoding ctokenBits ctokenBits)))

/-- The encoding of a word node with its token and its tag. -/
abbrev WTTB : BitEncoding (ℕ × ℕ × CToken × CToken) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding ctokenBits ctokenBits))

/-- The number of the tokens of a list of pairs before a position that pass a test. -/
abbrev countBeforePP (test : Program (CToken × ((ℕ × (CToken × CToken)) × I)) Bool
    (prodBitEncoding ctokenBits (prodBitEncoding (prodBitEncoding NB (prodBitEncoding ctokenBits ctokenBits)) eI))
    BB) : Program ((ℕ × (CToken × CToken)) × I) ℕ
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding ctokenBits ctokenBits)) eI) NB :=
  naturalListSum.comp (mapWithProgram (mapWithProgram (takeP ((projectFirst NB _).comp (entProgram _)) (inProgram ps))
      ((projectFirst ctokenBits ctokenBits).comp (entProgram _)))
    (ifProgram test (natProgram 1) (natProgram 0)))

/-- **The word nodes of a list of tokens with their tags**, as a program. -/
def wordTagsP : Program I (List (ℕ × ℕ × CToken × CToken)) eI (listBitEncoding WTTB) :=
  flatMapWithProgram (enumProgram ps)
    (ifProgram (isWordTokP ((projectFirst ctokenBits ctokenBits).comp ((projectSecond NB _).comp (entProgram _))))
      (singleProgram ((countBeforePP ps (isWordTokP (entProgram _))).fanout ((countBeforePP ps (isLeafTokP (entProgram _))).fanout
        ((projectSecond NB _).comp (entProgram _)))))
      (constant _ (listBitEncoding WTTB) []))

theorem wordTagsP_run (i : I) : (wordTagsP ps).run i = wordTagsFrom (ps.run i) 0 0 := by
  rw [wordTagsFrom_eq]
  simp only [wordTagsP, flatMapWithProgram_run, enumProgram_run]
  congr 1
  funext p
  simp only [ifProgram_run, isWordTokP_run, Program.comp_run, projectSecond_run, projectFirst_run, entProgram_run]
  split
  · simp [countBeforePP, singleProgram_run, countProgram_eq_sum, List.map_take, isWordTok, isLeafTok]
  · simp [constant_run]

end Prog

/-! ## The first entry passing a test -/

theorem find?_eq_findIdx? {α : Type} (p : α → Bool) (d : α) :
    ∀ l : List α, l.find? p = (l.findIdx? p).map fun i => l.getD i d
  | [] => rfl
  | a :: l => by
      by_cases ha : p a
      · simp [List.find?_cons, List.findIdx?_cons, ha]
      · simp only [List.find?_cons, List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte, Option.map_map]
        rw [find?_eq_findIdx? p d l]
        congr 1

section Find

variable {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
  (t : Program (A × I) Bool (prodBitEncoding eA eI) BB) (d : A)

/-- **The first entry of a list passing a test**, as a program. -/
def findP : Program I (Option A) eI (optionBitEncoding eA) :=
  obindProgram (findIdxP l t) 0 ((optionSome eA).comp (getDP (entProgram NB) (inProgram l) d))

@[simp] theorem findP_run (i : I) : (findP l t d).run i = (l.run i).find? fun a => t.run (a, i) := by
  rw [find?_eq_findIdx? _ d, findP, obindProgram_run, findIdxP_run]
  cases (l.run i).findIdx? fun a => t.run (a, i) with
  | none => rfl
  | some k => simp [getDP_run, entProgram_run, inProgram_run, optionSome_run]

end Find


/-! ## Small programs -/

section Small

variable {J : Type} {eJ : BitEncoding J}

/-- The equality of two booleans, as a program. -/
def eqBoolP (x y : Program J Bool eJ BB) : Program J Bool eJ BB := ifProgram x y (notP y)

@[simp] theorem eqBoolP_run (x y : Program J Bool eJ BB) (j : J) : (eqBoolP x y).run j = decide (x.run j = y.run j) := by
  unfold eqBoolP
  rw [ifProgram_run, notP_run]
  generalize x.run j = a
  generalize y.run j = b
  cases a <;> cases b <;> rfl

/-- The equality of two tokens, as a program. -/
def tokEqP (x y : Program J CToken eJ ctokenBits) : Program J Bool eJ BB :=
  let p1 (t : Program J CToken eJ ctokenBits) : Program J ℕ eJ NB := (projectFirst NB _).comp t
  let p2 (t : Program J CToken eJ ctokenBits) : Program J ℕ eJ NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let p3 (t : Program J CToken eJ ctokenBits) : Program J (ℕ × Bool) eJ PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let p4 (t : Program J CToken eJ ctokenBits) : Program J (ℕ × Bool) eJ PB :=
    (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  andBP (eqNatP (p1 x) (p1 y)) (andBP (eqNatP (p2 x) (p2 y)) (andBP
    (andBP (eqNatP ((projectFirst NB BB).comp (p3 x)) ((projectFirst NB BB).comp (p3 y)))
      (eqBoolP ((projectSecond NB BB).comp (p3 x)) ((projectSecond NB BB).comp (p3 y))))
    (andBP (eqNatP ((projectFirst NB BB).comp (p4 x)) ((projectFirst NB BB).comp (p4 y)))
      (eqBoolP ((projectSecond NB BB).comp (p4 x)) ((projectSecond NB BB).comp (p4 y))))))

@[simp] theorem tokEqP_run (x y : Program J CToken eJ ctokenBits) (j : J) :
    (tokEqP x y).run j = (x.run j == y.run j) := by
  simp only [tokEqP, andBP_run, eqNatP_run, eqBoolP_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
      of_decide_eq_true h5, of_decide_eq_true h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4, decide_eq_true h5,
      decide_eq_true h6⟩

end Small

/-! ## The labels at a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The label of the leaf of its own of a word node of `D⁺`, from its token**, by the label programs of the
starts. -/
theorem wordExtraLab_eq_exLab (r : Record) (lensP : Program Record (List ℕ) recordData LNB)
    (xlabTP xlabBP : Program ((ℕ × ℕ) × Record) ℕ (prodBitEncoding LabB recordData) NB)
    (hxT : ∀ o m, xlabTP.run ((o, m), r) =
      Record.startLabel Cat K r (((Record.bankWalk Cat K r o m).map Prod.fst).getD (0, 0)))
    (hxB : ∀ o, xlabBP.run ((o, 0), r) = Record.startLabel Cat K r
      ((((Record.letterWalk Cat K r (o, 0)).bind (Record.normStart Cat K r)).map Prod.fst).getD (0, 0)))
    (hlens : ∀ s : ℕ × Bool, (lensP.run r).getD s.1 0 = (portWordAt (Record.tws Cat K r) s).length)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    (exLabRP lensP xlabTP xlabBP).run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.wordExtraLab Cat K r e := by
  rw [exLabRP_run, wordExtraLab_nodeTok _ _ _ _ 0 0 e he]
  obtain ⟨off, o, c⟩ := e
  cases c <;> simp only [Record.wordExtraLab, Record.extraSeed, Record.extraWalk, hxT, hxB, hlens] <;> rfl

end Record

/-! ## The label program -/

section LabProg

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The test of a special node**, as a program on the number of the node and the record. -/
def specNodeP : Program (ℕ × Record) Bool (prodBitEncoding NB recordData) BB :=
  let e := getDP (projectFirst NB recordData) (exprsP (projectSecond NB recordData)) (.cup 0)
  orBP (isNatProgram (enodeTagP e) 10) (orBP (isNatProgram (enodeTagP e) 0) (isNatProgram (enodeTagP e) 8))

@[simp] theorem specNodeP_run (k : ℕ) (r : Record) : specNodeP.run (k, r) = Record.specNode r k := by
  simp only [specNodeP, orBP_run, isNatProgram_run, enodeTagP, Program.comp_run, enodeFieldsP_run, getDP_run,
    exprsP_run, projectFirst_run, projectSecond_run]
  unfold Record.specNode
  generalize r.exprs.getD k (.cup 0) = e
  cases e <;> simp [ENode.fields]

variable (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))
  (pubLabP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)

/-- **A label with its variable translated**, as a program: the variable of the label of `pubLabP` read by
`varOfP`. -/
def labVarP (labP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)
    (varOfP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) :
    Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  (varOfP.comp (((projectFirst NB NB).comp labP).fanout (projectSecond wTB recordData))).fanout
    ((projectSecond NB NB).comp labP)

@[simp] theorem labVarP_run (labP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)
    (varOfP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (x : EX Record) :
    (labVarP labP varOfP).run x = (varOfP.run ((labP.run x).1, x.2), (labP.run x).2) := by
  simp [labVarP]

/-- The default word node with its token and tag. -/
abbrev dfltWT : ℕ × ℕ × CToken × CToken := (0, 0, (0, 0, (0, false), (0, false)), (0, 0, (0, false), (0, false)))

/-- **The label of the leaf of its own of a word node of the evaluation expression**, as a program on the word node
(its offset, its leaf and its token) and the record: the label `pubLabP` of the word node of `D⁺` with the same tag,
`(0, 0)` off the ordinary word nodes. -/
def privLabP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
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
  (optionGetD LabB (0, 0)).comp (obindProgram (findP (privWT.comp rr) tx dfltWT) dfltWT
    (ifProgram (specNodeP.comp (((projectFirst NB _).comp τ).fanout r1)) (constant _ (optionBitEncoding LabB) none)
      (obindProgram (findP (pubWT.comp r1) ty dfltWT) dfltWT
        ((optionSome LabB).comp (pubLabP.comp (yw.fanout (r1.comp (projectSecond WTTB _))))))))

theorem privLabP_eq (w : ℕ × ℕ × CToken) (r : Record) :
    (privLabP privWT pubWT pubLabP).run (w, r) =
      (((privWT.run r).find? fun x => decide (x.1 = w.1)).bind fun x =>
        if Record.specNode r x.2.2.2.1 then none else
          ((pubWT.run r).find? fun y => y.2.2.2 == x.2.2.2).bind fun y =>
            some (pubLabP.run ((y.1, y.2.1, y.2.2.1), r))).getD (0, 0) := by
  simp only [privLabP, Program.comp_run, optionGetD_run, obindProgram_run, findP_run, projectFirst_run,
    projectSecond_run, eqNatP_run, ifProgram_run, Program.fanout_run, specNodeP_run, tokEqP_run, constant_run,
    optionSome_run]
  rfl

/-- **A word node of `D⁺` with its token and tag is a word node of `D⁺`** at its offset, with its leaf and its
token. -/
theorem pubWordTags_node (r : Record)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {y : ℕ × ℕ × CToken × CToken} (hy : y ∈ Record.pubWordTags Cat K r) :
    ∃ e' ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, (wordNodesFrom (Record.plusD Cat K r) 0 0)[y.1]? = some e' ∧
      e'.1 = y.1 ∧ e'.2.1 = y.2.1 ∧ nodeTok e'.2.2 = y.2.2.1 := by
  obtain ⟨hokQ, -⟩ := pubTags_tagOK Cat K r hsQ
  have hyw : (y.1, y.2.1, y.2.2.1) ∈ wordToksFrom (Record.plusD Cat K r).tokens 0 0 := by
    rw [← map_wordTagsFrom _ (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])]
    exact List.mem_map_of_mem hy
  rw [wordToksFrom_tokens] at hyw
  obtain ⟨e₁, he₁, hee⟩ := List.mem_map.mp hyw
  simp only [Prod.mk.injEq] at hee
  obtain ⟨h1, h2, h3⟩ := hee
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he₁
  exact ⟨e₁, he₁, by rw [← h1, List.getElem?_eq_getElem hl, hg], h1, h2, h3⟩

/-- **The program of the labels prints the labels of the leaves of their own of the evaluation expression**
(`Record.privExtraLab`), when the word nodes with their tags are printed and `pubLabP` prints the labels of `D⁺`. -/
theorem privLabP_run (r : Record) (hPv : privWT.run r = Record.privWordTags Cat Ev K starts r)
    (hPb : pubWT.run r = Record.pubWordTags Cat K r)
    (varOf : ℕ → ℕ)
    (hpub : ∀ e' ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, pubLabP.run ((e'.1, e'.2.1, nodeTok e'.2.2), r) =
      (varOf (Record.wordExtraLab Cat K r e').1, (Record.wordExtraLab Cat K r e').2))
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (e : ℕ × ℕ × CExpr P.R.signature) :
    (privLabP privWT pubWT pubLabP).run ((e.1, e.2.1, nodeTok e.2.2), r) =
      Record.privExtraLab Cat Ev K starts varOf r e := by
  rw [privLabP_eq, hPv, hPb]
  unfold Record.privExtraLab Record.privSiteMap Record.privTagOf
  cases hx : (Record.privWordTags Cat Ev K starts r).find? (fun x => decide (x.1 = e.1)) with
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
            simp only [Option.bind_some, hget, Option.getD_some]
            rw [← h1, ← h2, ← h3]
            exact hpub e' he'

end LabProg

end SymPlGH.Paper.Section14Record
