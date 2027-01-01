module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainTable

/-!
# The descending table of the ribbons: the programs (Section 14.10, 'Runs and ribbons')

The step of the table (`bodyP`), the entries of the table read off the context of the chains (`tEntriesP`), the
table itself (`chainTableP`, one fold whose state grows by at most a multiple of each entry), and the chain, the ends,
the pieces and the ends of a piece of a flattened node (`chainOfFP`, `chainEndsP`, `chainPiecesP`, `pieceEndsP`), with
their runs at a record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run revProgram revProgram_run idxsProgram idxsProgram_run natMulProgram natMulProgram_run flatMapWithProgram
  flatMapWithProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run)

theorem filterMap_eq_flatMap_toList {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons, h, ih]

theorem onlyC_eq {α : Type} (l : List α) (d : α) : onlyC l = if l.length = 1 then some (l.getD 0 d) else none := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [onlyC]

/-! ## The step -/

section Step

/-- The input of a step: the table and an entry. -/
abbrev TZ := List (Option CC) × TEnt
/-- The encoding of the input of a step. -/
abbrev TZB : BitEncoding TZ := prodBitEncoding tabB tEntB

abbrev tSt : Program TZ (List (Option CC)) TZB tabB := projectFirst tabB tEntB
abbrev tX : Program TZ TEnt TZB tEntB := projectSecond tabB tEntB
abbrev tRoots : Program TZ (List OB) TZB (listBitEncoding OBB) := (projectFirst _ _).comp ((projectFirst _ _).comp tX)
abbrev tSds : Program TZ (List SDat) TZB (listBitEncoding SDatB) := (projectSecond _ _).comp ((projectFirst _ _).comp tX)
abbrev tQ : Program TZ (ℕ × SCtx) TZB (prodBitEncoding NB sCtxB) := (projectSecond _ _).comp tX
abbrev tNode : Program TZ ℕ TZB NB := (projectFirst NB sCtxB).comp tQ

/-- The chain of a root as a program. -/
def rootChainP {Z : Type} {eZ : BitEncoding Z} (B : Program Z OB eZ OBB) : Program Z CC eZ CCB :=
  (singleProgram ((((constant _ BB false).fanout (B.fanout (constant _ (prodBitEncoding NB NB) (0, 0)))).fanout
    (constant _ BB false)))).fanout (EvenProg.consP B (singleProgram B))

theorem rootChainP_run {Z : Type} {eZ : BitEncoding Z} (B : Program Z OB eZ OBB) (z : Z) :
    (rootChainP B).run z = rootChainC (B.run z) := by
  simp [rootChainP, rootChainC]

/-- The context of the body of a slot. -/
abbrev SZ := SDat × TZ
abbrev SZB : BitEncoding SZ := prodBitEncoding SDatB TZB

/-- The chain of a child slot as a program (a list of at most one chain). -/
def slotChainP : Program SZ (List CC) SZB CCsB :=
  let sd : Program SZ SDat SZB SDatB := entProgram SDatB
  let i := (projectFirst NB NB).comp ((projectFirst _ _).comp sd)
  let ic := (projectFirst _ _).comp sd
  let d := (projectFirst NB BB).comp ((projectFirst PB _).comp ((projectSecond _ _).comp sd))
  let b := (projectSecond NB BB).comp ((projectFirst PB _).comp ((projectSecond _ _).comp sd))
  let n := (projectFirst NB NB).comp ((projectFirst _ NB).comp ((projectSecond PB _).comp ((projectSecond _ _).comp sd)))
  let m := (projectSecond NB NB).comp ((projectFirst _ NB).comp ((projectSecond PB _).comp ((projectSecond _ _).comp sd)))
  let V := (projectSecond _ NB).comp ((projectSecond PB _).comp ((projectSecond _ _).comp sd))
  let X := tNode.comp (projectSecond SDatB TZB)
  let st := tSt.comp (projectSecond SDatB TZB)
  -- inside the body of a stored parent chain
  let C : Program (CC × SZ) CC (prodBitEncoding CCB SZB) CCB := entProgram CCB
  let sub (e : Program (CC × SZ) OB (prodBitEncoding CCB SZB) OBB) : Program (CC × SZ) OB (prodBitEncoding CCB SZB) OBB :=
    let ee := sp4 e
    let off := ifProgram ee (subP (subP (addP (sp3 e) (inProgram n)) (inProgram d)) (inProgram m)) (addP (sp3 e) (inProgram d))
    let mn (x : Program (CC × SZ) ℕ (prodBitEncoding CCB SZB) NB) := ifProgram (leP x (inProgram V)) x (inProgram V)
    (mn (sp1 e)).fanout ((mn (sp2 e)).fanout ((mn off).fanout (ifProgram ee (notP (inProgram b)) (inProgram b))))
  optCaseE (getDP (subP (subP i X) (natProgram 1)) st none)
    (singleProgram ((singleProgram ((((constant _ BB true).fanout ((constant _ OBB ob0).fanout (inProgram ic))).fanout
      (constant _ BB false)))).fanout (EvenProg.consP (sub (endAP C)) (singleProgram (sub (endBP C))))))
    (constant _ _ [])

theorem minIf (x V : ℕ) : (if x ≤ V then x else V) = min x V := by
  split <;> omega

theorem slotChainP_run (sd : SDat) (z : TZ) : slotChainP.run (sd, z) = (slotChainC z.1 z.2.2.1 sd).toList := by
  unfold slotChainP slotChainC
  rw [optCaseE_run]
  simp only [getDP_run, subP_run, natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
  cases z.1.getD (sd.1.1 - z.2.2.1 - 1) none with
  | none => simp
  | some Ci =>
      simp only [Option.map_some, Option.toList_some, singleProgram_run, Program.fanout_run, constant_run,
        EvenProg.consP_run, inProgram_run, entProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
        natProgram_run, ifProgram_run, leP_run, subP_run, addP_run, notP_run]
      rw [show Ci.2.getD 0 ob0 = endA Ci from rfl, show Ci.2.getD 1 ob0 = endB Ci from rfl]
      generalize endA Ci = e1
      generalize endB Ci = e2
      obtain ⟨a1, a2, a3, a4⟩ := e1
      obtain ⟨b1, b2, b3, b4⟩ := e2
      cases a4 <;> cases b4 <;> simp [clampC, subBlockC, minIf]
      all_goals first | (constructor <;> split <;> omega) | (split <;> omega)

/-- The pieces of the node of an entry, as a program. -/
def chPiecesP : Program TZ (List CC) TZB CCsB :=
  appP (mapWithProgram tRoots (rootChainP (entProgram OBB))) (flatMapWithProgram tSds slotChainP)

theorem chPiecesP_run (z : TZ) : chPiecesP.run z = piecesC z.1 z.2 := by
  simp only [chPiecesP, piecesC, appP_run, mapWithProgram_run, rootChainP_run, entProgram_run, flatMapWithProgram_run, slotChainP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, filterMap_eq_flatMap_toList]

/-- **The step of the table as a program.** -/
def bodyP : Program TZ (Option CC) TZB (optionBitEncoding CCB) :=
  let sp := (spliceChainsP occAdjP).comp (chPiecesP.fanout tQ)
  ifProgram (isNatProgram (lengthProgram sp) 1) ((optionSome CCB).comp (getDP (natProgram 0) sp ([], []))) (constant _ _ none)

theorem bodyProgram_run (z : TZ) : bodyP.run z = bodyC z.1 z.2 := by
  unfold bodyP bodyC
  rw [onlyC_eq _ ([], [])]
  simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Program.fanout_run, spliceChainsP_run, chPiecesP_run,
    projectSecond_run, optionSome_run, getDP_run, natProgram_run, constant_run]
  split <;> simp_all

/-- One step of the table as a program. -/
def tabStepP : Program TZ (List (Option CC)) TZB tabB := EvenProg.consP bodyP tSt

theorem tabStepP_run (st : List (Option CC)) (x : TEnt) : tabStepP.run (st, x) = tabStep st x := by
  simp [tabStepP, tabStep, bodyProgram_run]

end Step

/-! ## The entries and the table -/

section Table

variable {n : ℕ} (S : CouponSignature n)

/-- The context of the step test read off the context of the chains. -/
def sctxProgram : Program CCtx SCtx CCtxB sCtxB :=
  let cx : Program CCtx CCtx CCtxB CCtxB := Program.identity CCtxB
  (cWs cx).fanout ((cLens cx).fanout ((filterWithProgram (cToks cx) (isLeafTokP (entProgram ctokenBits))).fanout
    (flatPairsP (cToks cx) (cLens cx) S)))

/-- The bound of the numbers of the ends, read off the context of the chains. -/
def ribbonBoundP {Z : Type} {eZ : BitEncoding Z} (cx : Program Z CCtx eZ CCtxB) : Program Z ℕ eZ NB :=
  addP (lengthProgram (filterWithProgram (cToks cx) (isLeafTokP (entProgram ctokenBits))))
    (natMulProgram (addP (natMulProgram (natProgram 2) (cN0 cx)) (natProgram 3)) (sumP (cLens cx)))

/-- The data of the child slots of the node of the input, as a program. -/
def sdsP : Program QC (List SDat) qCB (listBitEncoding SDatB) :=
  let ic : Program ((ℕ × ℕ) × QC) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) qCB) (prodBitEncoding NB NB) :=
    entProgram _
  let cx : Program ((ℕ × ℕ) × QC) CCtx (prodBitEncoding (prodBitEncoding NB NB) qCB) CCtxB := inProgram chX
  let X : Program ((ℕ × ℕ) × QC) ℕ (prodBitEncoding (prodBitEncoding NB NB) qCB) NB := inProgram chQ
  let s : Program (FR × ((ℕ × ℕ) × QC)) FR _ fRB := entProgram fRB
  flatMapWithProgram flatSlotsP
    (optCaseE (slotOfP.comp (ic.fanout cx))
      (singleProgram ((inProgram ic).fanout ((((projectFirst NB BB).comp ((projectSecond NB _).comp s)).fanout
        ((projectSecond NB BB).comp ((projectSecond NB _).comp s))).fanout
        (((cLen (inProgram cx) ((projectFirst NB NB).comp (inProgram ic))).fanout (cLen (inProgram cx) (inProgram X))).fanout
          (ribbonBoundP (inProgram cx))))))
      (constant _ _ []))

/-- **The entry of the table at the node of the input, as a program.** -/
def tEntryP : Program QC TEnt qCB tEntB :=
  (directRootsP.fanout (sdsP)).fanout (chQ.fanout ((sctxProgram S).comp chX))

/-- The entries of the table, from the last flattened node to the first. -/
def tEntriesP : Program CCtx (List TEnt) CCtxB (listBitEncoding tEntB) :=
  let cx : Program CCtx CCtx CCtxB CCtxB := Program.identity CCtxB
  mapWithProgram (revProgram ((idxsProgram NB).comp (takeP (cN0 cx) (cLens cx)))) (tEntryP S)

/-- **The table of the chains of the flattened nodes as a program.** -/
def chainTableP : Program CCtx (List (Option CC)) CCtxB tabB :=
  (linFold tabB tEntB tabStepP 600 40 (fun st x => by rw [tabStepP_run]; exact tabStep_size st x)).comp
    ((constant _ tabB []).fanout (tEntriesP S))

/-- **The chain of a flattened node as a program.** -/
def chainOfFP : Program QC (Option CC) qCB (optionBitEncoding CCB) :=
  ifProgram (ltP chQ (cN0 chX)) (getDP chQ ((chainTableP S).comp chX) none)
    (bodyP.comp ((constant _ tabB []).fanout (tEntryP S)))

/-- **The ends of the chain of a flattened node as a program.** -/
def chainEndsP : Program QC (Option (OB × OB)) qCB (optionBitEncoding (prodBitEncoding OBB OBB)) :=
  optCaseE (chainOfFP S) ((optionSome _).comp ((endAP (entProgram CCB)).fanout (endBP (entProgram CCB)))) (constant _ _ none)

/-- **The pieces of the chain of a flattened node as a program.** -/
def chainPiecesP : Program QC (List PC) qCB (listBitEncoding PCB) :=
  optCaseE (chainOfFP S) (pcsP (entProgram CCB)) (constant _ _ [])

end Table

/-! ## The runs at a record -/

section Runs

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The context of the chains of a record. -/
abbrev Record.cctx : CCtx := cctxOf (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program)

theorem n0_le_tws : Cat.n0 r.program ≤ (Record.tws Cat K r).length := by
  have h1 := n0_lt_n1_plus Cat r.program
  have h2 := Cat.le_length_plusProgram r.program
  show Cat.n0 r.program ≤ (Cat.plusProgram r.program).length
  omega

theorem sctxP_record : (sctxProgram P.R.signature).run (Record.cctx Cat K r) = Record.tSctx Cat K r := by
  simp only [sctxProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, Program.identity_run,
    filterWithProgram_run, isLeafTokP_run, entProgram_run, Record.cctx, cctxOf, Record.tSctx, sctxOf]
  rw [flatPairsP_run _ _ P.R.signature (Record.tws Cat K r) (Record.plusTagged Cat K r).2 _ rfl rfl]

theorem ribbonBoundP_record {Z : Type} {eZ : BitEncoding Z} (cx : Program Z CCtx eZ CCtxB) (z : Z)
    (h : cx.run z = Record.cctx Cat K r) : (ribbonBoundP cx).run z = Record.ribbonBound Cat K r := by
  simp only [ribbonBoundP, addP_run, lengthProgram_run, filterWithProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, h, Record.cctx, cctxOf, isLeafTokP_run, entProgram_run, natMulProgram_run, natProgram_run, sumP_run,
    Record.ribbonBound, lensSum]

theorem sdsP_record (X : ℕ) : sdsP.run (X, Record.cctx Cat K r) = Record.sdsOf Cat K r X := by
  unfold sdsP Record.sdsOf
  rw [filterMap_eq_flatMap_toList]
  simp only [flatMapWithProgram_run]
  rw [show Record.cctx Cat K r = (Record.tws Cat K r, (wordLens (Record.tws Cat K r),
    (Cat.n0 r.program, (Record.plusTagged Cat K r).2.tokens))) from rfl,
    flatSlotsP_run _ _ _ _ (n0_le_tws Cat K r), ← flatSlots_eq]
  apply List.flatMap_congr
  intro ic _
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run]
  rw [slotOfP_run, ← slotOf_eq]
  cases Record.slotOf Cat K r ic.1 ic.2 with
  | none => simp
  | some s =>
      simp only [singleProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
        inProgram_run, getDP_run, Option.map_some, Option.toList_some, List.cons.injEq, and_true]
      rw [ribbonBoundP_record Cat K r _ _ rfl]
      simp [Record.flen, word_length]

theorem tEntryP_record (X : ℕ) : (tEntryP P.R.signature).run (X, Record.cctx Cat K r) = Record.entryOf Cat K r X := by
  simp only [tEntryP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, sdsP_record,
    sctxP_record, Record.entryOf]
  rw [show Record.cctx Cat K r = cctxOf (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program) from rfl,
    directRootsP_record]

/-- **The table of the chains at a record**: the chain of every flattened node. -/
theorem chainTableP_record : (chainTableP P.R.signature).run (Record.cctx Cat K r) =
    (List.range (Cat.n0 r.program)).map fun X => (Record.chainOfF Cat K r X).map Chain.code := by
  have hl : (wordLens (Record.tws Cat K r)).length = (Record.tws Cat K r).length := by
    rw [SymPlGH.Record.Direct.CoreProg.wordLens_eq, List.length_map, WordProgram.reads,
      WordProgram.length_readsFrom]; simp
  have hn := n0_le_tws Cat K r
  have hf := table_fold Cat K r (Cat.n0 r.program) le_rfl
  rw [List.take_of_length_le (by simp)] at hf
  simp only [Nat.sub_self, Nat.zero_add] at hf
  rw [← hf]
  simp only [chainTableP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, tEntriesP, mapWithProgram_run,
    revProgram_run, idxsProgram_run, takeP_run, Program.identity_run, projectFirst_run, projectSecond_run, List.foldl_map,
    tabStepP_run]
  rw [show (Record.cctx Cat K r).2.1 = wordLens (Record.tws Cat K r) from rfl,
    show (Record.cctx Cat K r).2.2.1 = Cat.n0 r.program from rfl, List.length_take, hl, Nat.min_eq_left hn]
  congr 1
  funext st X
  rw [tEntryP_record]

/-- **The chain of a flattened node at a record.** -/
theorem chainOfFP_record (X : ℕ) : (chainOfFP P.R.signature).run (X, Record.cctx Cat K r) =
    (Record.chainOfF Cat K r X).map Chain.code := by
  unfold chainOfFP
  simp only [ifProgram_run, ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, chainTableP_record,
    Program.fanout_run, constant_run, bodyProgram_run, tEntryP_record]
  split
  · next h =>
    have h' : X < Cat.n0 r.program := of_decide_eq_true h
    rw [List.getD_eq_getElem _ _ (by simpa using h'), List.getElem_map, List.getElem_range]
  · next h =>
    have h' : ¬ X < Cat.n0 r.program := fun hh => h (decide_eq_true hh)
    exact bodyC_spec Cat K r X [] (fun i h1 h2 => absurd (lt_trans h1 h2) h')

/-- **The ends of the ribbon of an original node at a record**, at its flattened address. -/
theorem chainEndsP_record (q : ℕ) :
    (chainEndsP P.R.signature).run (Cat.flatAddr r.program q, Record.cctx Cat K r) =
      (Record.chainEnds Cat K r q).map fun e => (e.1.code, e.2.code) := by
  unfold chainEndsP Record.chainEnds
  rw [optCaseE_run, chainOfFP_record]
  cases Record.chainOfF Cat K r (Cat.flatAddr r.program q) <;> simp [Chain.code, endA, endB, optionSome_run]

/-- **The pieces of the ribbon of an original node at a record**, at its flattened address. -/
theorem chainPiecesP_record (q : ℕ) :
    (chainPiecesP P.R.signature).run (Cat.flatAddr r.program q, Record.cctx Cat K r) =
      (Record.chainPieces Cat K r q).map Piece.code := by
  unfold chainPiecesP Record.chainPieces
  rw [optCaseE_run, chainOfFP_record]
  cases Record.chainOfF Cat K r (Cat.flatAddr r.program q) <;> simp [Chain.code]

end Runs

/-! ## The ends of a piece -/

section PieceEnds

/-- A piece of the ribbon of a node, with the context. -/
abbrev PQ := (ℕ × PC) × CCtx
/-- The encoding of a piece with the context. -/
abbrev PQB : BitEncoding PQ := prodBitEncoding (prodBitEncoding NB PCB) CCtxB

/-- The ends of a chain as a pair. -/
abbrev OB2B : BitEncoding (OB × OB) := prodBitEncoding OBB OBB

/-- The child block of an occurrence tuple as a program. -/
def subBlockP {Z : Type} {eZ : BitEncoding Z} (n d m : Program Z ℕ eZ NB) (b : Program Z Bool eZ BB)
    (B : Program Z OB eZ OBB) : Program Z OB eZ OBB :=
  (sp1 B).fanout ((sp2 B).fanout ((ifProgram (sp4 B) (subP (subP (addP (sp3 B) n) d) m) (addP (sp3 B) d)).fanout
    (ifProgram (sp4 B) (notP b) b)))

theorem subBlockP_run {Z : Type} {eZ : BitEncoding Z} (n d m : Program Z ℕ eZ NB) (b : Program Z Bool eZ BB)
    (B : Program Z OB eZ OBB) (z : Z) :
    (subBlockP n d m b B).run z = subBlockC (n.run z) (d.run z) (m.run z) (b.run z) (B.run z) := by
  simp only [subBlockP, subBlockC, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    ifProgram_run, subP_run, addP_run, notP_run]
  obtain ⟨x1, x2, x3, x4⟩ := B.run z
  cases x4 <;> cases b.run z <;> simp

variable {n : ℕ} (S : CouponSignature n)

/-- **The ends of a piece of the ribbon of a flattened node as a program.** -/
def pieceEndsP : Program PQ (Option (OB × OB)) PQB (optionBitEncoding OB2B) :=
  let X : Program PQ ℕ PQB NB := (projectFirst NB PCB).comp (projectFirst _ CCtxB)
  let p : Program PQ PC PQB PCB := (projectSecond NB PCB).comp (projectFirst _ CCtxB)
  let cx : Program PQ CCtx PQB CCtxB := projectSecond _ CCtxB
  let tag := (projectFirst BB _).comp ((projectFirst PSCB BB).comp p)
  let B := (projectFirst OBB _).comp ((projectSecond BB _).comp ((projectFirst PSCB BB).comp p))
  let ic := (projectSecond OBB (prodBitEncoding NB NB)).comp ((projectSecond BB _).comp ((projectFirst PSCB BB).comp p))
  let i := (projectFirst NB NB).comp ic
  let fl := (projectSecond PSCB BB).comp p
  -- inside the stored chain of the parent, and the place of the slot
  let Ci : Program (FR × (CC × PQ)) CC _ CCB := (entProgram CCB).comp (projectSecond fRB _)
  let sP : Program (FR × (CC × PQ)) FR _ fRB := entProgram fRB
  let up (y : Program PQ ℕ PQB NB) : Program (FR × (CC × PQ)) ℕ _ NB := inProgram (inProgram y)
  let sub (e : Program (FR × (CC × PQ)) OB _ OBB) :=
    subBlockP (cLen (inProgram (inProgram cx)) (up i)) ((projectFirst NB BB).comp ((projectSecond NB _).comp sP))
      (cLen (inProgram (inProgram cx)) (up X)) ((projectSecond NB BB).comp ((projectSecond NB _).comp sP)) e
  let slotCase : Program PQ (Option (OB × OB)) PQB (optionBitEncoding OB2B) :=
    optCaseE ((chainOfFP S).comp (i.fanout cx))
      (optCaseE (slotOfP.comp ((inProgram ic).fanout (inProgram cx)))
        ((optionSome OB2B).comp ((sub (endAP Ci)).fanout (sub (endBP Ci)))) (constant _ _ none))
      (constant _ _ none)
  let e := ifProgram tag slotCase ((optionSome OB2B).comp (B.fanout B))
  let o : Program ((OB × OB) × PQ) (OB × OB) _ OB2B := entProgram OB2B
  optCaseE e ((optionSome OB2B).comp (ifProgram (inProgram fl) (((projectSecond OBB OBB).comp o).fanout ((projectFirst OBB OBB).comp o)) o))
    (constant _ _ none)

end PieceEnds

section PieceEndsRuns

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The witness of a step between two occurrences of `X` at a record, as a program.** -/
theorem occStepDataP_record (X : ℕ) (B B' : OccBlock) :
    (stepDataP (Program.identity SQB)).run ((X, (B.code, B'.code)), Record.tSctx Cat K r) =
      (Record.occStepData Cat K r X B B').map StepData.code :=
  stepDataP_spec _ _ X B B'

/-- **The ends of a piece of the ribbon of `X` at a record.** -/
theorem pieceEndsP_record (X : ℕ) (pc : Piece) :
    (pieceEndsP P.R.signature).run ((X, pc.code), Record.cctx Cat K r) =
      (Record.pieceEnds Cat K r X pc).map fun e => (e.1.code, e.2.code) := by
  obtain ⟨src, fl⟩ := pc
  unfold pieceEndsP Record.pieceEnds
  rw [optCaseE_run]
  cases src with
  | root B =>
      cases fl <;> simp [Piece.code, PieceSrc.code, optionSome_run]
  | slot i c =>
      simp only [Piece.code, PieceSrc.code, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        ite_true, optCaseE_run, Program.fanout_run]
      rw [chainOfFP_record]
      cases hC : Record.chainOfF Cat K r i with
      | none => cases fl <;> simp
      | some Ci =>
          simp only [Option.map_some, Option.bind_some, inProgram_run, Program.fanout_run, Program.comp_run,
            projectFirst_run, projectSecond_run]
          rw [show Record.cctx Cat K r = (Record.tws Cat K r, (wordLens (Record.tws Cat K r),
            (Cat.n0 r.program, (Record.plusTagged Cat K r).2.tokens))) from rfl, slotOfP_run, ← slotOf_eq]
          cases Record.slotOf Cat K r i c with
          | none => cases fl <;> simp
          | some s =>
              cases fl <;>
                simp [optionSome_run, subBlockP_run, ← subBlock_code, Chain.code, endA, endB, Record.flen,
                  word_length, entProgram_run, getDP_run]

end PieceEndsRuns

end SymPlGH.Paper.Section14Record
