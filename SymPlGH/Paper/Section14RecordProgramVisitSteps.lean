module

public import SymPlGH.Paper.Section14RecordProgramVisitFold
public import SymPlGH.Paper.Section14RecordProgramVacFull
public import SymPlGH.Paper.Section14RecordProgramShadedJuxt

/-!
# The elementary steps of the contents after the visit by machines (proof of Theorem 14.10, `The diagram`)

The coded visits in host order (`taggedP`), the cups of a face (`faceCupsP`), the two sides of `κQ` read on the first
and last visits (`unrenameP`), the cups that wrap (`wrapsP`), the place of the new reading in the old one (`shiftP`),
the letter positions of the cups (`cupPositionsP`) and the elementary steps of a content (`contentStepsP`) are
computed by machines on every record of the shape of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run zipP zipP_run
  dropP dropP_run takeP takeP_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run subP subP_run singleProgram
  singleProgram_run notP notP_run isNatProgram isNatProgram_run)

local notation "andP" => SymPlGH.Record.Direct.CompileProg.andP

/-! ## Equal sides of items -/

section Ks

variable {J : Type} {eJ : BitEncoding J}

/-- The equality of two booleans. -/
def boolEqP (x y : Program J Bool eJ BB) : Program J Bool eJ BB := ifProgram x y (notP y)

@[simp] theorem boolEqP_run (x y : Program J Bool eJ BB) (j : J) : (boolEqP x y).run j = decide (x.run j = y.run j) := by
  simp only [boolEqP, ifProgram_run, notP_run]
  cases x.run j <;> cases y.run j <;> rfl

/-- **The two items have the same key and side** (`RItem.ks`). -/
def ksEqP (a b : Program J RItem eJ ritemBits) : Program J Bool eJ BB :=
  andP (eqP (itKeyP a) (itKeyP b))
    (andP (boolEqP ((optionIsSome BB).comp (itSideP a)) ((optionIsSome BB).comp (itSideP b)))
      (boolEqP ((optionGetD BB false).comp (itSideP a)) ((optionGetD BB false).comp (itSideP b))))

theorem optBool_eq_iff (s t : Option Bool) : s = t ↔ (s.isSome = t.isSome ∧ s.getD false = t.getD false) := by
  cases s with
  | none => cases t with
    | none => simp
    | some b => simp
  | some a => cases t with
    | none => simp
    | some b => simp

@[simp] theorem ksEqP_run (a b : Program J RItem eJ ritemBits) (j : J) :
    (ksEqP a b).run j = ((a.run j).ks == (b.run j).ks) := by
  simp only [ksEqP, SymPlGH.Record.Direct.CompileProg.andP_run, eqP_run, boolEqP_run, Program.comp_run,
    optionIsSome_run, optionGetD_run]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
  simp only [itKeyP_run, itSideP_run, RItem.ks, Prod.mk.injEq, optBool_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, decide_eq_true h2, decide_eq_true h3⟩

/-- A list holds an entry with a property (`List.any`), by the machine of the property. -/
def anyP {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (p : Program (A × J) Bool (prodBitEncoding eA eJ) BB) : Program J Bool eJ BB :=
  memP (natProgram 1) (mapWithProgram l (ifProgram p (natProgram 1) (natProgram 0)))

@[simp] theorem anyP_run {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (p : Program (A × J) Bool (prodBitEncoding eA eJ) BB) (j : J) :
    (anyP l p).run j = (l.run j).any fun a => p.run (a, j) := by
  rw [any_eq_mem_ones]
  simp only [anyP, memP_run, natProgram_run, mapWithProgram_run, ifProgram_run]

end Ks

/-! ## The visits and the cups -/

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

/-- The entering side of a coded visit (`WBVisitKeys.enterC`). -/
def enterCP (v : Program J (Bool × ℕ × ℕ) eJ visitBits) : Program J RItem eJ ritemBits :=
  let e := (projectFirst NB NB).comp ((projectSecond BB _).comp v)
  let k := (projectSecond NB NB).comp ((projectSecond BB _).comp v)
  ifProgram ((projectFirst BB _).comp v) (ritemP (W.fringeKeyP e k) (constant _ _ (some false)) W.PQ) (W.enterItemP e)
/-- The leaving side of a coded visit (`WBVisitKeys.leaveC`). -/
def leaveCP (v : Program J (Bool × ℕ × ℕ) eJ visitBits) : Program J RItem eJ ritemBits :=
  let e := (projectFirst NB NB).comp ((projectSecond BB _).comp v)
  let k := (projectSecond NB NB).comp ((projectSecond BB _).comp v)
  ifProgram ((projectFirst BB _).comp v) (ritemP (W.fringeKeyP e k) (constant _ _ (some true)) W.PQ) (W.leaveItemP e)

theorem enterCP_run (v : Program J (Bool × ℕ × ℕ) eJ visitBits) (j : J) :
    (W.enterCP v).run j = (V j).enterC (r.run j) (v.run j) := by
  unfold WBVisitKeys.enterC
  simp only [enterCP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, ritemP_run, W.fringeKeyP_run,
    constant_run, W.PQ_run, W.enterItemP_run]
theorem leaveCP_run (v : Program J (Bool × ℕ × ℕ) eJ visitBits) (j : J) :
    (W.leaveCP v).run j = (V j).leaveC (r.run j) (v.run j) := by
  unfold WBVisitKeys.leaveC
  simp only [leaveCP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, ritemP_run, W.fringeKeyP_run,
    constant_run, W.PQ_run, W.leaveItemP_run]

/-- **The coded visits in host order, each with its edge** (`WBVisitKeys.visitTaggedC`). -/
def taggedP : Program J (List (ℕ × (Bool × ℕ × ℕ))) eJ (listBitEncoding tagBits) :=
  let e : Program (ℕ × J) ℕ (prodBitEncoding NB eJ) NB := entProgram NB
  let W₁ := W.liftV (A := ℕ) (eA := NB)
  let k : Program (ℕ × (ℕ × J)) ℕ (prodBitEncoding NB (prodBitEncoding NB eJ)) NB := entProgram NB
  let fr := mapWithProgram (indicesP (stretchOfP (inProgram r) e))
    ((constant _ BB true).fanout ((inProgram e).fanout k))
  let co := ifProgram (W₁.visitedVP (RP (graphP (inProgram r)) e))
    (singleProgram ((constant _ BB false).fanout ((RP (graphP (inProgram r)) e).fanout (natProgram 0)))) (constant _ _ [])
  flatMapWithProgram W.host (mapWithProgram (appP fr co) ((inProgram e).fanout (entProgram visitBits)))

theorem taggedP_run (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    W.taggedP.run j = (V j).visitTaggedC (r.run j) := by
  unfold WBVisitKeys.visitTaggedC WBVisitKeys.stretch
  simp only [taggedP, flatMapWithProgram_run, W.host_run j hj]
  apply List.flatMap_congr
  intro e _
  simp only [mapWithProgram_run, appP_run, ifProgram_run, indicesP_run, stretchOfP_run,
    inProgram_run, entProgram_run, Record.stretchOf, Program.fanout_run, constant_run, singleProgram_run, RP_run, graphP_run,
    natProgram_run]
  rw [(W.liftV (A := ℕ) (eA := NB)).visitedVP_run _ (e, j) hj]
  simp only [RP_run, graphP_run, inProgram_run, entProgram_run]

/-- **The cups of a run of tagged coded visits** (`WBVisitKeys.tagCupsC`). -/
def tagCupsCP (l : Program J (List (ℕ × (Bool × ℕ × ℕ))) eJ (listBitEncoding tagBits)) :
    Program J (List (ℕ × (RItem × RItem))) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding ritemBits ritemBits))) :=
  let W₁ := W.liftV (A := (ℕ × (Bool × ℕ × ℕ)) × (ℕ × (Bool × ℕ × ℕ))) (eA := prodBitEncoding tagBits tagBits)
  let ab := entProgram (eA := prodBitEncoding tagBits tagBits) (eI := eJ)
  let a := (projectFirst tagBits tagBits).comp ab
  let b := (projectSecond tagBits tagBits).comp ab
  mapWithProgram (zipP (0, (false, 0, 0)) l (dropP (natProgram 1) l))
    (((projectFirst NB visitBits).comp b).fanout
      ((W₁.leaveCP ((projectSecond NB visitBits).comp a)).fanout (W₁.enterCP ((projectSecond NB visitBits).comp b))))

theorem tagCupsCP_run (l : Program J (List (ℕ × (Bool × ℕ × ℕ))) eJ (listBitEncoding tagBits)) (j : J) :
    (W.tagCupsCP l).run j = (V j).tagCupsC (r.run j) (l.run j) := by
  unfold WBVisitKeys.tagCupsC
  simp only [tagCupsCP, mapWithProgram_run, zipP_run, dropP_run, natProgram_run, List.drop_one]
  apply List.map_congr_left
  intro ab _
  simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
  rw [(W.liftV).leaveCP_run _ (ab, j), (W.liftV).enterCP_run _ (ab, j)]
  rfl

/-- **The cups of a face** (`WBVisitKeys.faceCups`). -/
def faceCupsP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List (RItem × RItem)) eJ (listBitEncoding (prodBitEncoding ritemBits ritemBits)) :=
  let c := entProgram (eA := prodBitEncoding NB (prodBitEncoding ritemBits ritemBits)) (eI := eJ)
  let w := entProgram (eA := NB) (eI := prodBitEncoding (prodBitEncoding NB (prodBitEncoding ritemBits ritemBits)) eJ)
  mapWithProgram (filterWithProgram (W.tagCupsCP W.taggedP)
      (anyP (inProgram (faceDartsP f)) (eqP (RP (graphP (inProgram (inProgram r))) w) (inProgram ((projectFirst NB _).comp c)))))
    ((projectSecond NB _).comp c)

theorem faceCupsP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.faceCupsP f).run j = (V j).faceCups (r.run j) (f.run j) := by
  rw [WBVisitKeys.faceCups_eq]
  simp only [faceCupsP, mapWithProgram_run, filterWithProgram_run, W.tagCupsCP_run, W.taggedP_run j hj, anyP_run, inProgram_run,
    faceDartsP_run, eqP_run, RP_run, graphP_run, entProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]
  congr 1

end VisitMachines

/-! ## The readings and the cups of a face -/

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

local notation "cupsBits" => listBitEncoding (prodBitEncoding ritemBits ritemBits)
local notation "itsBits" => listBitEncoding ritemBits

/-- **The two sides of `κQ` read on the first and last visits** (`WBVisitKeys.unrename`). -/
def unrenameP (it : Program J RItem eJ ritemBits) : Program J RItem eJ ritemBits :=
  let t := W.taggedP
  let ne := notP (isNatProgram (lengthProgram t) 0)
  let hd := (projectSecond NB visitBits).comp (getDP (natProgram 0) t (0, (false, 0, 0)))
  let lst := (projectSecond NB visitBits).comp (getDP (subP (lengthProgram t) (natProgram 1)) t (0, (false, 0, 0)))
  ifProgram (andP ne (ksEqP (W.enterCP hd) it)) (ritemP W.kQ (constant _ _ (some false)) W.PQ)
    (ifProgram (andP ne (ksEqP (W.leaveCP lst) it)) (ritemP W.kQ (constant _ _ (some true)) W.PQ) it)

theorem unrenameP_run (it : Program J RItem eJ ritemBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.unrenameP it).run j = (V j).unrename (r.run j) (it.run j) := by
  unfold WBVisitKeys.unrename
  rw [WBVisitKeys.visitList_head, WBVisitKeys.visitList_last]
  simp only [unrenameP, ifProgram_run, SymPlGH.Record.Direct.CompileProg.andP_run, notP_run, isNatProgram_run, lengthProgram_run,
    W.taggedP_run j hj, ksEqP_run, W.enterCP_run, W.leaveCP_run, Program.comp_run, projectSecond_run, getDP_run,
    natProgram_run, subP_run, ritemP_run, W.kQ_run, W.PQ_run, constant_run]
  rcases h : (V j).visitTaggedC (r.run j) with _ | ⟨a, l⟩
  · simp
  · have hl : (a :: l).getLast? = some ((a :: l).getD ((a :: l).length - 1) (0, (false, 0, 0))) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getD_eq_getElem?_getD]
    simp only [List.length_cons, Nat.add_eq_zero, one_ne_zero, and_false, decide_false, Bool.not_false,
      Bool.true_and, List.head?_cons, Option.map_some, hl, Option.some.injEq, List.getD_cons_zero]
    by_cases h1 : ((V j).enterC (r.run j) a.2).ks = (it.run j).ks
    · simp [h1]
    · by_cases h2 : ((V j).leaveC (r.run j) ((a :: l).getD (l.length + 1 - 1) (0, false, 0, 0)).2).ks = (it.run j).ks
      · simp [h1, h2]
      · simp [h1, h2]

/-- The item is a side of a cup of the list (`WBVisitKeys.inCups`). -/
def inCupsP (C : Program J (List (RItem × RItem)) eJ cupsBits) (it : Program J RItem eJ ritemBits) :
    Program J Bool eJ BB :=
  let c := entProgram (eA := prodBitEncoding ritemBits ritemBits) (eI := eJ)
  anyP C (ifProgram (ksEqP ((projectFirst ritemBits ritemBits).comp c) (inProgram it)) (constant _ BB true)
    (ksEqP ((projectSecond ritemBits ritemBits).comp c) (inProgram it)))

theorem inCupsP_run (C : Program J (List (RItem × RItem)) eJ cupsBits) (it : Program J RItem eJ ritemBits) (j : J) :
    (inCupsP C it).run j = WBVisitKeys.inCups (C.run j) (it.run j) := by
  unfold WBVisitKeys.inCups
  simp only [inCupsP, anyP_run]
  congr 1
  funext c
  simp only [ifProgram_run, ksEqP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    constant_run]
  cases (c.1.ks == (it.run j).ks) <;> rfl

/-- A cup joins the last item of the reading to its first (`WBVisitKeys.wraps`). -/
def wrapsP (C : Program J (List (RItem × RItem)) eJ cupsBits) (N : Program J (List RItem) eJ itsBits) :
    Program J Bool eJ BB :=
  let c := entProgram (eA := prodBitEncoding ritemBits ritemBits) (eI := eJ)
  let N' := inProgram (A := RItem × RItem) (eA := prodBitEncoding ritemBits ritemBits) N
  anyP C (andP (notP (isNatProgram (lengthProgram N') 0))
    (andP (ksEqP (getDP (subP (lengthProgram N') (natProgram 1)) N' ⟨0, none, 0⟩) ((projectFirst ritemBits ritemBits).comp c))
      (ksEqP (getDP (natProgram 0) N' ⟨0, none, 0⟩) ((projectSecond ritemBits ritemBits).comp c))))

theorem wrapsP_run (C : Program J (List (RItem × RItem)) eJ cupsBits) (N : Program J (List RItem) eJ itsBits) (j : J) :
    (wrapsP C N).run j = WBVisitKeys.wraps (C.run j) (N.run j) := by
  unfold WBVisitKeys.wraps
  simp only [wrapsP, anyP_run]
  congr 1
  funext c
  simp only [SymPlGH.Record.Direct.CompileProg.andP_run, notP_run, isNatProgram_run, lengthProgram_run, inProgram_run, ksEqP_run,
    getDP_run, subP_run, natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
  rcases h : N.run j with _ | ⟨a, l⟩
  · simp
  · have hl : (a :: l).getLast? = some ((a :: l).getD ((a :: l).length - 1) ⟨0, none, 0⟩) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getD_eq_getElem?_getD]
    simp [hl]

end VisitMachines

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

local notation "cupsBits" => listBitEncoding (prodBitEncoding ritemBits ritemBits)
local notation "itsBits" => listBitEncoding ritemBits

/-- The new reading, read from its last item when a cup wraps (`WBVisitKeys.startReading`). -/
def startReadingP (C : Program J (List (RItem × RItem)) eJ cupsBits) (N : Program J (List RItem) eJ itsBits) :
    Program J (List RItem) eJ itsBits :=
  ifProgram (wrapsP C N) (rotateListP N (subP (lengthProgram N) (natProgram 1))) N

theorem startReadingP_run (C : Program J (List (RItem × RItem)) eJ cupsBits) (N : Program J (List RItem) eJ itsBits)
    (j : J) : (startReadingP C N).run j = WBVisitKeys.startReading (C.run j) (N.run j) := by
  unfold WBVisitKeys.startReading
  simp only [startReadingP, ifProgram_run, wrapsP_run, rotateListP_run, subP_run, lengthProgram_run, natProgram_run]

/-- **The place of the new reading in the old one** (`WBVisitKeys.shift`). -/
def shiftP (C : Program J (List (RItem × RItem)) eJ cupsBits) (O N : Program J (List RItem) eJ itsBits) :
    Program J ℕ eJ NB :=
  let L := filterWithProgram (startReadingP C N) (notP (inCupsP (inProgram C) (entProgram ritemBits)))
  let a := getDP (natProgram 0) L ⟨0, none, 0⟩
  ifProgram (isNatProgram (lengthProgram L) 0) (natProgram 0)
    (idxOfProgram (natProgram 1) (mapWithProgram O (ifProgram (ksEqP (entProgram ritemBits) (inProgram (W.unrenameP a))) (natProgram 1) (natProgram 0))))

theorem shiftP_run (C : Program J (List (RItem × RItem)) eJ cupsBits) (O N : Program J (List RItem) eJ itsBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.shiftP C O N).run j = (V j).shift (r.run j) (C.run j) (O.run j) (N.run j) := by
  unfold WBVisitKeys.shift
  have hL : (filterWithProgram (startReadingP C N) (notP (inCupsP (inProgram C) (entProgram ritemBits)))).run j =
      (WBVisitKeys.startReading (C.run j) (N.run j)).filter fun it => !WBVisitKeys.inCups (C.run j) it := by
    simp only [filterWithProgram_run, startReadingP_run, notP_run, inCupsP_run, inProgram_run, entProgram_run]
  simp only [shiftP, ifProgram_run, isNatProgram_run, lengthProgram_run, hL]
  rcases h : (WBVisitKeys.startReading (C.run j) (N.run j)).filter (fun it => !WBVisitKeys.inCups (C.run j) it)
    with _ | ⟨a, l⟩
  · simp
  · simp only [List.length_cons, Nat.add_eq_zero, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
      ite_false, List.head?_cons, idxOfProgram_run, natProgram_run, mapWithProgram_run]
    have ha : (getDP (natProgram 0) (filterWithProgram (startReadingP C N) (notP (inCupsP (inProgram C) (entProgram ritemBits))))
        ⟨0, none, 0⟩).run j = a := by
      rw [getDP_run, hL, h]; rfl
    rw [findIdx_eq_idxOf_ones]
    congr 1
    apply List.map_congr_left
    intro it _
    simp only [ifProgram_run, ksEqP_run, entProgram_run, inProgram_run]
    rw [W.unrenameP_run _ j hj, ha]
    rfl

/-- **The letter positions of the cups** in a reading (`WBVisitKeys.cupPositions`). -/
def cupPositionsP (r : Program J Record eJ recordData) (C : Program J (List (RItem × RItem)) eJ cupsBits)
    (N : Program J (List RItem) eJ itsBits) :
    Program J (List ℕ) eJ LNB :=
  let k := entProgram (eA := NB) (eI := eJ)
  let c := entProgram (eA := prodBitEncoding ritemBits ritemBits) (eI := prodBitEncoding NB eJ)
  mapWithProgram (filterWithProgram (indicesP N)
      (anyP (inProgram C) (ksEqP ((projectFirst ritemBits ritemBits).comp c) (inProgram (getDP k (inProgram N) ⟨0, none, 0⟩)))))
    (itemsLenP (programP (inProgram r)) (takeP k (inProgram N)))

theorem cupPositionsP_run (r : Program J Record eJ recordData) (C : Program J (List (RItem × RItem)) eJ cupsBits)
    (N : Program J (List RItem) eJ itsBits) (j : J) :
    (cupPositionsP r C N).run j = WBVisitKeys.cupPositions (r.run j) (C.run j) (N.run j) := by
  unfold WBVisitKeys.cupPositions
  simp only [cupPositionsP, mapWithProgram_run, filterWithProgram_run, indicesP_run]
  rw [List.filter_congr (q := fun k => (C.run j).any fun c => some c.1.ks == ((N.run j)[k]?).map RItem.ks)]
  · apply List.map_congr_left
    intro k _
    simp [itemsLenP_run, takeP_run, programP_run, itemsLen, sbItemsLen]
  · intro k hk
    rw [List.mem_range] at hk
    simp only [anyP_run, inProgram_run, ksEqP_run, Program.comp_run, projectFirst_run, entProgram_run, getDP_run,
      List.getElem?_eq_getElem hk, Option.map_some, List.getD_eq_getElem _ _ hk]
    simp

end VisitMachines

end SymPlGH.Paper.Section14Record
