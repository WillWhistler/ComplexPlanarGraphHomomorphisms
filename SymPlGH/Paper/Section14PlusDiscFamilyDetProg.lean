module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetSem
public import SymPlGH.Paper.Section14PlusDiscFamilyReadFull
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapSideProg

/-!
# The quantities of the events of a detached tree, as programs (Lemma 14.36)

The matching of the blocks is one pass whose state holds only indices (`dtMatchSwP`, `dtPairsP`): a step grows it by
at most a multiple of the size of its event, so the pass is a program on every input. The running sums of the events
are sums of the maps of the events over a prefix or a suffix; the quantities of a block are sums over the events
between its two ends. Every quantity of the events that the tokens read is so a program (`dtOffP`, `dtJP`, `dtCloseP`,
`dtItemsP`, `dtRefsP`, `dtReadP`, `dtFcP`, `dtFrontP`), equal to its definition (`dtFrontP_run` and the like).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB RB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (idxOfProgram idxOfProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run orBP orBP_run)

/-! ## The matching as a pass -/

/-- The matching step recording each pair as the closing index, then the opening index. -/
def dtMatchSw (st : List ℕ × List (ℕ × ℕ)) (q : ℕ × Ev) : List ℕ × List (ℕ × ℕ) :=
  if q.2.isOpen then (q.1 :: st.1, st.2)
  else if q.2.isClose then
    match st.1 with
    | [] => st
    | s :: r => (r, st.2 ++ [(q.1, s)])
  else st

theorem foldl_dtMatchSw : ∀ (l : List (ℕ × Ev)) (st : List ℕ × List (ℕ × ℕ)),
    l.foldl dtMatchSw (st.1, st.2.map Prod.swap) =
      ((l.foldl dtMatchStep st).1, (l.foldl dtMatchStep st).2.map Prod.swap)
  | [], st => rfl
  | q :: l, st => by
      rw [List.foldl_cons, List.foldl_cons]
      have h : dtMatchSw (st.1, st.2.map Prod.swap) q = ((dtMatchStep st q).1, (dtMatchStep st q).2.map Prod.swap) := by
        unfold dtMatchSw dtMatchStep
        by_cases ho : q.2.isOpen = true
        · simp [ho]
        · by_cases hc : q.2.isClose = true
          · rcases st with ⟨_ | ⟨s, r⟩, out⟩ <;> simp [ho, hc]
          · simp [ho, hc]
      rw [h]
      exact foldl_dtMatchSw l _

/-! ## The fields of an event -/

section Fields

variable {J : Type} {eJ : BitEncoding J} (e : Program J Ev eJ evBits)

/-- The fields of an event. -/
def evFP : Program J (ℕ × List CToken × ℕ × ℕ × ℕ) eJ evFieldsBits :=
  (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp e

def evTagP : Program J ℕ eJ NB := (projectFirst NB _).comp (evFP e)
def evAP : Program J ℕ eJ NB :=
  (projectFirst NB (prodBitEncoding NB NB)).comp ((projectSecond TB _).comp ((projectSecond NB _).comp (evFP e)))
def evBP : Program J ℕ eJ NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp (evFP e))))
def evCP : Program J ℕ eJ NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp (evFP e))))

@[simp] theorem evTagP_run (x : J) : (evTagP e).run x = (e.run x).fields.1 := rfl
@[simp] theorem evAP_run (x : J) : (evAP e).run x = (e.run x).fields.2.2.1 := rfl
@[simp] theorem evBP_run (x : J) : (evBP e).run x = (e.run x).fields.2.2.2.1 := rfl
@[simp] theorem evCP_run (x : J) : (evCP e).run x = (e.run x).fields.2.2.2.2 := rfl

theorem ev_open_eq (ev : Ev) : (decide (ev.fields.1 = 4) || decide (ev.fields.1 = 7)) = ev.isOpen := by
  cases ev <;> rfl

theorem ev_close_eq (ev : Ev) : (decide (ev.fields.1 = 3) || decide (ev.fields.1 = 1)) = ev.isClose := by
  cases ev <;> rfl

/-- The test of an event opening a block. -/
def evOpenP : Program J Bool eJ BB := orBP (isNatProgram (evTagP e) 4) (isNatProgram (evTagP e) 7)

/-- The test of an event closing a block. -/
def evCloseP : Program J Bool eJ BB := orBP (isNatProgram (evTagP e) 3) (isNatProgram (evTagP e) 1)

@[simp] theorem evOpenP_run (x : J) : (evOpenP e).run x = (e.run x).isOpen := by
  simp only [evOpenP, orBP_run, isNatProgram_run, evTagP_run]
  exact ev_open_eq _

@[simp] theorem evCloseP_run (x : J) : (evCloseP e).run x = (e.run x).isClose := by
  simp only [evCloseP, orBP_run, isNatProgram_run, evTagP_run]
  exact ev_close_eq _

end Fields

/-! ## The matching step as a program -/

abbrev dtMsB : BitEncoding (List ℕ × List (ℕ × ℕ)) := prodBitEncoding LNB (listBitEncoding (prodBitEncoding NB NB))
abbrev dtQB : BitEncoding (ℕ × Ev) := prodBitEncoding NB evBits

/-- **The matching step**, as a program. -/
def dtMatchSwP : Program ((List ℕ × List (ℕ × ℕ)) × (ℕ × Ev)) (List ℕ × List (ℕ × ℕ)) (prodBitEncoding dtMsB dtQB) dtMsB :=
  let st := projectFirst dtMsB dtQB
  let q := projectSecond dtMsB dtQB
  let k := (projectFirst NB evBits).comp q
  let e := (projectSecond NB evBits).comp q
  let stk := (projectFirst LNB _).comp st
  let out := (projectSecond LNB _).comp st
  let push := (consP k stk).fanout out
  let pop := (dropP (natProgram 1) stk).fanout (appP out (singleProgram (k.fanout (getDP (natProgram 0) stk 0))))
  ifProgram (evOpenP e) push
    (ifProgram (evCloseP e) (ifProgram (isNatProgram (lengthProgram stk) 0) st pop) st)

theorem dtMatchSwP_run (st : List ℕ × List (ℕ × ℕ)) (q : ℕ × Ev) : dtMatchSwP.run (st, q) = dtMatchSw st q := by
  obtain ⟨stk, out⟩ := st
  obtain ⟨k, e⟩ := q
  simp only [dtMatchSwP, dtMatchSw, ifProgram_run, evOpenP_run, evCloseP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, consP_run, isNatProgram_run, lengthProgram_run, dropP_run, appP_run,
    singleProgram_run, getDP_run, natProgram_run]
  by_cases ho : e.isOpen = true
  · simp [ho]
  · by_cases hc : e.isClose = true
    · rcases stk with _ | ⟨s, r⟩ <;> simp [ho, hc]
    · simp [ho, hc]

theorem dtMatchSw_size (st : List ℕ × List (ℕ × ℕ)) (q : ℕ × Ev) :
    dtMsB.size (dtMatchSw st q) ≤ dtMsB.size st + 2 * dtQB.size q + 4 := by
  obtain ⟨stk, out⟩ := st
  obtain ⟨k, e⟩ := q
  unfold dtMatchSw
  simp only [dtMsB, dtQB, prodBitEncoding_size, sz_NB, sz_LNB]
  by_cases ho : e.isOpen = true
  · simp only [ho, ite_true, listBitEncoding_size_cons']; omega
  · by_cases hc : e.isClose = true
    · simp only [ho, hc, ite_true, Bool.false_eq_true, ite_false]
      rcases stk with _ | ⟨s, r⟩
      · simp only; omega
      · simp only [listBitEncoding_size_cons', lsize_snoc, prodBitEncoding_size, sz_NB]; omega
    · simp only [ho, hc, Bool.false_eq_true, ite_false]; omega

/-! ## The programs of the events -/

section Progs

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (L : Program I (List Ev) eI evsB)

/-- **The pairs of the blocks**, closing index first. -/
def dtPairsP : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)) :=
  (projectSecond LNB _).comp ((linFold dtMsB dtQB dtMatchSwP 2 4 (fun st q => by
      rw [dtMatchSwP_run]; exact dtMatchSw_size st q)).comp
    ((constant eI dtMsB ([], [])).fanout (enumProgram L)))

theorem enum_eq_dtIxs (l : List Ev) : (l.mapIdx fun k a => (k, a)) = dtIxs l 0 := by
  rw [dtIxs_eq_mapIdx]; simp

theorem dtPairsP_run (x : I) : (dtPairsP L).run x = (dtPairsOf (L.run x)).map Prod.swap := by
  have hrun : (fun s y => dtMatchSwP.run (s, y)) = dtMatchSw := funext fun s => funext fun y => dtMatchSwP_run s y
  simp only [dtPairsP, Program.comp_run, projectSecond_run, linFold_run, Program.fanout_run, constant_run,
    enumProgram_run, hrun, enum_eq_dtIxs]
  have := foldl_dtMatchSw (dtIxs (L.run x) 0) ([], [])
  simp only [List.map_nil] at this
  rw [this]; rfl

theorem dtGetD_idxOf (k : ℕ) : ∀ l : List (ℕ × ℕ),
    (l.map Prod.snd).getD ((l.map Prod.fst).idxOf k) 0 = ((l.find? fun q => q.1 == k).map Prod.snd).getD 0
  | [] => rfl
  | q :: l => by
      by_cases h : q.1 = k
      · simp [h, List.idxOf_cons_self]
      · have h' : (q.1 == k) = false := by simpa using h
        rw [List.map_cons, List.map_cons, List.idxOf_cons, h', List.find?_cons, h']
        exact dtGetD_idxOf k l

variable {J : Type} {eJ : BitEncoding J}

/-- **The event closing the block opened at `k`**, from the pairs. -/
def dtCloseP (pairs : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB))) (k : Program J ℕ eJ NB) :
    Program J ℕ eJ NB :=
  getDP (idxOfProgram k (mapWithProgram pairs ((projectSecond NB NB).comp (entProgram _))))
    (mapWithProgram pairs ((projectFirst NB NB).comp (entProgram _))) 0

theorem dtCloseP_run (pairs : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)))
    (k : Program J ℕ eJ NB) (x : J) (l : List Ev) (hp : pairs.run x = (dtPairsOf l).map Prod.swap) :
    (dtCloseP pairs k).run x = dtCloseOf l (k.run x) := by
  simp only [dtCloseP, getDP_run, idxOfProgram_run, mapWithProgram_run, hp, Program.comp_run, projectSecond_run,
    projectFirst_run, entProgram_run, List.map_map]
  rw [dtCloseOf, ← dtGetD_idxOf]
  rfl

/-- The amounts of the events on the positions of the gaps, the lengths of their words and their counters. -/
def dtPosEP : Program (Ev × I) ℕ (prodBitEncoding evBits eI) NB :=
  let e := entProgram (eI := eI) evBits
  let w := cutWidthP CP (inProgram ws) (inProgram lens) (evAP e)
  let el := evLenP Cat CP ws lens
  ifProgram (isNatProgram (evTagP e) 4) w
    (ifProgram (isNatProgram (evTagP e) 3) (addP el el) (ifProgram (isNatProgram (evTagP e) 2) el (natProgram 0)))

def dtNegEP : Program (Ev × I) ℕ (prodBitEncoding evBits eI) NB :=
  let e := entProgram (eI := eI) evBits
  ifProgram (isNatProgram (evTagP e) 3) (cutWidthP CP (inProgram ws) (inProgram lens) (evAP e)) (natProgram 0)

def dtCostEP : Program (Ev × I) ℕ (prodBitEncoding evBits eI) NB :=
  let e := entProgram (eI := eI) evBits
  ifProgram (isNatProgram (evTagP e) 1) (natProgram 1)
    (ifProgram (isNatProgram (evTagP e) 2) (addP (evCP e) (natProgram 1)) (natProgram 0))

theorem oflat_len_any (ws : WordProgram) (p : ℕ) (b : Bool) :
    (oflat Cat ws p b).length = (oflat Cat ws p true).length := by
  rw [← cutDB_width Cat ws p b, cutDB_width Cat ws p true]

theorem dtWidth_run (ev : Ev) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (cutWidthP CP (inProgram ws) (inProgram lens) (evAP (entProgram (eI := eI) evBits))).run (ev, x) =
      (oflat Cat (ws.run x) ev.fields.2.2.1 true).length := by
  rw [cutWidthP_run CP _ _ _ (ev, x) (by simpa using hl) true]; simp

theorem dtPosEP_run (ev : Ev) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (dtPosEP CP ws lens).run (ev, x) = dtPosE Cat (ws.run x) ev := by
  have hw := dtWidth_run CP ws lens ev x hl
  simp only [dtPosEP, ifProgram_run, isNatProgram_run, evTagP_run, entProgram_run, hw, addP_run, natProgram_run,
    evLenP_run Cat CP ws lens ev x hl]
  cases ev <;> simp [Ev.fields, dtPosE, two_mul, oflat_len_any]

theorem dtNegEP_run (ev : Ev) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (dtNegEP CP ws lens).run (ev, x) = dtNegE Cat (ws.run x) ev := by
  have hw := dtWidth_run CP ws lens ev x hl
  simp only [dtNegEP, ifProgram_run, isNatProgram_run, evTagP_run, entProgram_run, hw, natProgram_run]
  cases ev <;> simp [Ev.fields, dtNegE, oflat_len_any]

theorem dtCostEP_run (ev : Ev) (x : I) : (dtCostEP (I := I) (eI := eI)).run (ev, x) = evCost ev := by
  cases ev <;> simp [dtCostEP, ifProgram_run, Ev.fields, evCost, evTagP_run, evCP_run]

end Progs

end SymPlGH.Paper.Section14Record
