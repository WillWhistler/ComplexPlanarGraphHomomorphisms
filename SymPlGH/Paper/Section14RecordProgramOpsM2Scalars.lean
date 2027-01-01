module

public import SymPlGH.Paper.Section14RecordProgramOpsFuse

/-!
# The data of the contraction by machines (Lemma 14.8 on records)

Machines for the data of the contraction at a dart `d` of a record (`m2Core`), read on the record and the dart: the
darts `z`, `b`, `R (L z)`, `ra`, `a`, `L b`, the bound of the keys, the two re-rooted trees, the moved interval and
its pieces and items, the string of the pieces and the nodes of the pieces. Each computes its datum on a record of
the shape `opShape` (where `ra` is read on the darts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

/-- A record and a dart. -/
abbrev M2In := Record × ℕ

/-- The encoding of a record and a dart. -/
abbrev rdBits : BitEncoding M2In := prodBitEncoding recordData NB

namespace M2

/-- The record. -/
abbrev m2rP : Program M2In Record rdBits recordData := projectFirst recordData NB
/-- The dart. -/
abbrev dP : Program M2In ℕ rdBits NB := projectSecond recordData NB
/-- The dart code. -/
abbrev gP : Program M2In DartCode rdBits dartBits := graphP m2rP

/-- The dart `z`. -/
def m2zSP : Program M2In ℕ rdBits NB := m2zP m2rP dP
/-- The dart `b = R z`. -/
def bP : Program M2In ℕ rdBits NB := RP gP m2zSP
/-- The dart `R (L z)`. -/
def rcP : Program M2In ℕ rdBits NB := RP gP (LP gP m2zSP)
/-- The dart `ra` before `b`. -/
def raProgram : Program M2In ℕ rdBits NB := lpreP m2rP bP
/-- The dart `a = R ra`. -/
def aP : Program M2In ℕ rdBits NB := RP gP raProgram
/-- The dart `L b`. -/
def LbP : Program M2In ℕ rdBits NB := LP gP bP
/-- The bound of the keys. -/
def m2BP : Program M2In ℕ rdBits NB := keyBoundP m2rP
/-- The key `2 B` of the new crossing. -/
def K₀P : Program M2In ℕ rdBits NB := natMulProgram (natProgram 2) m2BP
/-- The tree of `x` re-rooted at `ra`. -/
def txP : Program M2In RTree rdBits rtreeBits := rerootAtP m2rP m2BP raProgram
/-- The tree of `x'` re-rooted at `R (L z)`. -/
def tx'P : Program M2In RTree rdBits rtreeBits := rerootAtP m2rP m2BP rcP
/-- The moved interval. -/
def FzP : Program M2In (List (Bool × RTree)) rdBits (listBitEncoding (prodBitEncoding BB rtreeBits)) := m2IntervalP m2rP m2zSP
/-- The pieces of the moved interval. -/
def psP : Program M2In (List (ℕ × Bool)) rdBits piecesBits :=
  flattenProgram ((mapFramedList (piecesP.comp (projectSecond BB rtreeBits))).comp FzP)
/-- The items of the moved interval. -/
def movedP : Program M2In (List RItem) rdBits (listBitEncoding ritemBits) :=
  flattenProgram ((mapFramedList (ritemsP.comp (projectSecond BB rtreeBits))).comp FzP)
/-- The string of the pieces. -/
def wyP : Program M2In (WordProgram × ℕ) rdBits (prodBitEncoding programBits NB) := m2WriteP (programP m2rP) psP
/-- The nodes of the pieces. -/
def pnP : Program M2In (List ℕ) rdBits LNB := pieceNodesP (programP m2rP) psP

variable (x : M2In)

@[simp] theorem m2zSP_run : m2zSP.run x = x.1.m2z x.2 := by simp [m2zSP]
@[simp] theorem bP_run : bP.run x = x.1.graph.R (x.1.m2z x.2) := by simp [bP]
@[simp] theorem rcP_run : rcP.run x = x.1.graph.R (x.1.graph.L (x.1.m2z x.2)) := by simp [rcP]
theorem raProgram_run (h : x.1.graph.count ≤ x.1.graph.left.length + 1) : raProgram.run x = x.1.graph.m2ra (x.1.m2z x.2) := by
  simp only [raProgram, lpreP_run m2rP bP x h]; simp [DartCode.m2ra]
@[simp] theorem LbP_run : LbP.run x = x.1.graph.L (x.1.graph.R (x.1.m2z x.2)) := by simp [LbP]
@[simp] theorem m2BP_run : m2BP.run x = x.1.keyBound := by simp [m2BP]
@[simp] theorem K₀P_run : K₀P.run x = 2 * x.1.keyBound := by simp [K₀P]
@[simp] theorem tx'P_run : tx'P.run x = x.1.rerootAt x.1.keyBound (x.1.graph.R (x.1.graph.L (x.1.m2z x.2))) := by
  simp [tx'P, rerootAtP_run]
@[simp] theorem FzP_run : FzP.run x = x.1.m2Interval (x.1.m2z x.2) := by simp [FzP, m2IntervalP_run]

theorem progComp_fun {A B C : Type} {eA : BitEncoding A} {eB : BitEncoding B} {eC : BitEncoding C}
    (p : Program B C eB eC) (q : Program A B eA eB) : (p.comp q).run = fun y => p.run (q.run y) := rfl

@[simp] theorem psP_run : psP.run x = intervalPieces (x.1.m2Interval (x.1.m2z x.2)) := by
  simp only [psP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, FzP_run, progComp_fun,
    projectSecond_run, piecesP_run, intervalPieces, List.flatMap_def]
@[simp] theorem movedP_run : movedP.run x = intervalItems (x.1.m2Interval (x.1.m2z x.2)) := by
  simp only [movedP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, FzP_run, progComp_fun,
    projectSecond_run, ritemsP_run, intervalItems, List.flatMap_def]
@[simp] theorem wyP_run : wyP.run x = m2Write x.1.program (intervalPieces (x.1.m2Interval (x.1.m2z x.2))) := by
  simp [wyP, m2WriteP_run]
@[simp] theorem pnP_run : pnP.run x = pieceNodes x.1.program (intervalPieces (x.1.m2Interval (x.1.m2z x.2))) := by
  simp [pnP, pieceNodesP_run]

theorem txP_run (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    txP.run x = x.1.rerootAt x.1.keyBound (x.1.graph.m2ra (x.1.m2z x.2)) := by
  simp only [txP, rerootAtP_run, m2BP_run, raProgram_run x h]; rfl

/-! ## The merged tree, its normal form and the items -/

/-- The tokens of the merged tree before its normal form. -/
theorem m2Merge_code (ps : List (ℕ × Bool)) (K₀ Y : ℕ) (tx tx' : RTree) : (m2Merge ps K₀ Y tx tx').code =
    if ps.length = 0 then 0 :: 2 :: (tx.code ++ tx'.code) else 0 :: 2 :: ((1 :: K₀ :: Y :: 0 :: tx.code) ++ tx'.code) := by
  unfold m2Merge m2Raw
  rcases ps with _ | ⟨p, ps⟩ <;> simp [RTree.code, RForest.code, RForest.length]

/-- **The merged tree before its normal form.** -/
def mergedP : Program M2In RTree rdBits rtreeBits :=
  rtreeP (ifProgram (isNatProgram (lengthProgram psP) 0)
      (numsP [natProgram 0, natProgram 2] |> fun h => appP h (appP (rtreeCodeP txP) (rtreeCodeP tx'P)))
      (appP (numsP [natProgram 0, natProgram 2, natProgram 1, K₀P, (projectSecond programBits NB).comp wyP, natProgram 0])
        (appP (rtreeCodeP txP) (rtreeCodeP tx'P))))
    (fun x => m2Merge (psP.run x) (K₀P.run x) (wyP.run x).2 (txP.run x) (tx'P.run x)) fun x => by
      rw [m2Merge_code]
      simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, appP_run, numsP_run, natProgram_run, rtreeCodeP_run, Program.comp_run,
        Function.comp_apply, projectSecond_run, List.map_cons, List.map_nil, decide_eq_true_eq]
      split_ifs <;> rfl

/-- **The merged tree in normal form**, with the program, the next fresh key and the steps. -/
def nfProgram : Program M2In (RTree × NormS × List NormStep) rdBits
    (prodBitEncoding rtreeBits (prodBitEncoding normSBits (listBitEncoding normStepBits))) :=
  normTreeP.comp (mergedP.fanout (((projectFirst programBits NB).comp wyP).fanout (addP K₀P (natProgram 1))))

theorem nfProgram_run (x : M2In) : nfProgram.run x = (m2Merge (psP.run x) (K₀P.run x) (wyP.run x).2 (txP.run x) (tx'P.run x)).norm
    ((wyP.run x).1, K₀P.run x + 1) := by
  simp only [nfProgram, Program.comp_run, Function.comp_apply, Program.fanout_run, normTreeP_run, projectFirst_run,
    addP_run, natProgram_run]
  rfl

/-- **The steps for the items** (`m2Steps`). -/
def stepsAllP : Program M2In (List NormStep) rdBits (listBitEncoding normStepBits) :=
  let st : Program M2In (List NormStep) rdBits (listBitEncoding normStepBits) :=
    (projectSecond normSBits _).comp ((projectSecond rtreeBits _).comp nfProgram)
  ifProgram (isNatProgram (lengthProgram psP) 0)
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (normStepP ((natProgram 0).fanout (numsP [K₀P, natProgram 0, natProgram 0]))
      (fun x => .stub (K₀P.run x) 0 false) fun _ => rfl) st) st

theorem stepsAllP_run (x : M2In) : stepsAllP.run x = m2Steps (psP.run x) (K₀P.run x) (nfProgram.run x).2.2 := by
  unfold m2Steps
  simp only [stepsAllP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, normStepP_run, List.length_eq_zero_iff, decide_eq_true_eq]
  rfl

/-- The keys of the two re-rooted trees. -/
def newKeysP : Program M2In (List ℕ) rdBits LNB := appP (keysProgram.comp txP) (keysProgram.comp tx'P)

theorem newKeysP_run (x : M2In) : newKeysP.run x = (txP.run x).keys ++ (tx'P.run x).keys := by
  simp [newKeysP, keysProgram_run]

section Relabel

variable {I : Type} {eI : BitEncoding I}

/-- **An item after re-rooting** (`relabel`), by a machine. -/
def relabelP (B : Program I ℕ eI NB) (keys : Program I (List ℕ) eI LNB) (it : Program I RItem eI ritemBits) :
    Program I RItem eI ritemBits :=
  let f := (injOutP _ RItem.toFields RItem.toFields_injective).comp it
  let k : Program I ℕ eI NB := (projectFirst NB _).comp f
  let s : Program I (Option Bool) eI (optionBitEncoding BB) := (projectFirst _ NB).comp ((projectSecond NB _).comp f)
  let n : Program I ℕ eI NB := (projectSecond _ NB).comp ((projectSecond NB _).comp f)
  let s' : Program I (Option Bool) eI (optionBitEncoding BB) :=
    ifProgram ((optionIsSome BB).comp s) ((optionSome BB).comp (SymPlGH.Evaluation.Odd.Record.EvenProg.notP
      ((optionGetD BB false).comp s))) (constant _ _ none)
  ifProgram (SymPlGH.Record.Direct.CoreProg.memP (addP B k) keys) (ritemP (addP B k) s' n) it

theorem relabelP_run (B : Program I ℕ eI NB) (keys : Program I (List ℕ) eI LNB) (it : Program I RItem eI ritemBits)
    (i : I) : (relabelP B keys it).run i = relabel (B.run i) (keys.run i) (it.run i) := by
  obtain ⟨k, s, n⟩ := it.run i |> fun x => (x : RItem)
  unfold relabel
  have hit : ∀ x : RItem, it.run i = x → (relabelP B keys it).run i = relabel (B.run i) (keys.run i) x := by
    intro x hx
    obtain ⟨k, s, n⟩ := x
    have hf : ((injOutP (prodBitEncoding NB (prodBitEncoding (optionBitEncoding BB) NB)) RItem.toFields
        RItem.toFields_injective).comp it).run i = (k, s, n) := by
      show RItem.toFields (it.run i) = _
      rw [hx]; rfl
    simp only [relabelP, hf, ifProgram_run, SymPlGH.Record.Direct.CoreProg.memP_run, addP_run, Program.comp_run,
      Function.comp_apply, injOutP_run, hx, RItem.toFields, projectFirst_run, projectSecond_run, ritemP_run,
      optionIsSome_run, optionSome_run, SymPlGH.Evaluation.Odd.Record.EvenProg.notP_run, optionGetD_run,
      constant_run, relabel, decide_eq_true_eq]
    cases s with
    | none => simp
    | some b => simp
  exact hit _ rfl

end Relabel

/-! ## The items of the stretches -/

/-- The items of the stretch on the edge of a dart. -/
def stretchItemsP (e : Program M2In ℕ rdBits NB) : Program M2In (List RItem) rdBits (listBitEncoding ritemBits) :=
  flattenProgram ((mapFramedList (ritemsP.comp (projectSecond BB rtreeBits))).comp (stretchOfP m2rP e))

theorem stretchItemsP_run (e : Program M2In ℕ rdBits NB) (x : M2In) :
    (stretchItemsP e).run x = x.1.stretchItems (e.run x) := by
  simp only [stretchItemsP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run,
    stretchOfP_run, progComp_fun, projectSecond_run, ritemsP_run, Record.stretchItems, Record.stretchOf,
    List.flatMap_def]
  rfl

/-- The number of items of the stretch of `a`. -/
def naP : Program M2In ℕ rdBits NB := lengthProgram (stretchItemsP aP)
/-- The number of items of the stretch of `c = L z`. -/
def ncP : Program M2In ℕ rdBits NB := lengthProgram (stretchItemsP (LP gP m2zSP))

end M2

end SymPlGH.Paper.Section14Record
