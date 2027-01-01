module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerSwapPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScanBounds
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# Programs for the scan of the walk

Theorem 17.23: costed programs for one step of the scan of `CompilerScan`
(`bringLine`, `centreEvent`, `scanStep`) on coded states: the items as pairs of naturals and
booleans, the groups as group codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

variable {N : ℕ} {W : Type} (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N W ≃ Fin M)

/-! ## Coded states -/

/-- The code of an item: `(0, o)` for a leg, `(u + 1, false)` for a centre. -/
def itemCode : Item → ℕ × Bool
  | .leg o => (0, o)
  | .centre u => (u + 1, false)

/-- Bits of a list of pairs. -/
abbrev pairsBits : BitEncoding (List (ℕ × Bool)) := listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)

/-- Bits of a list of group codes. -/
abbrev codesBits (M : ℕ) : BitEncoding (List (GroupCode M)) := listBitEncoding (groupCodeBits M)

/-- A coded scan state: lines, done legs, item codes, group codes. -/
abbrev SCode (N M : ℕ) := List (LineLetter N) × List (ℕ × Bool) × List (ℕ × Bool) × List (GroupCode M)

/-- Bits of a coded scan state. -/
abbrev scodeBits (N M : ℕ) : BitEncoding (SCode N M) :=
  prodBitEncoding (wordBits N) (prodBitEncoding pairsBits (prodBitEncoding pairsBits (codesBits M)))

/-- The code of a scan state. -/
def encS (st : ScanState N W) : SCode N M :=
  (st.lines, st.done, st.items.map itemCode, st.groups.map (encodeGroup roleCode))

/-! ## Combinators on coded states -/

section Comb

variable {X : Type} {xb : BitEncoding X}

/-- The lines. -/
def scLines (s : Program X (SCode N M) xb (scodeBits N M)) : Program X (List (LineLetter N)) xb (wordBits N) :=
  (projectFirst (wordBits N) _).comp s
/-- The done legs. -/
def scDone (s : Program X (SCode N M) xb (scodeBits N M)) : Program X (List (ℕ × Bool)) xb pairsBits :=
  (projectFirst pairsBits _).comp ((projectSecond (wordBits N) _).comp s)
/-- The item codes. -/
def scItems (s : Program X (SCode N M) xb (scodeBits N M)) : Program X (List (ℕ × Bool)) xb pairsBits :=
  (projectFirst pairsBits (codesBits M)).comp ((projectSecond pairsBits _).comp ((projectSecond (wordBits N) _).comp s))
/-- The group codes. -/
def scGroups (s : Program X (SCode N M) xb (scodeBits N M)) : Program X (List (GroupCode M)) xb (codesBits M) :=
  (projectSecond pairsBits (codesBits M)).comp ((projectSecond pairsBits _).comp ((projectSecond (wordBits N) _).comp s))
/-- The focus: lines and done legs. -/
def scFocus (s : Program X (SCode N M) xb (scodeBits N M)) : Program X ℕ xb natBitEncoding :=
  add.comp (((lengthFramedList (lineBits N)).comp (scLines s)).fanout
    ((lengthFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scDone s)))
/-- Assemble a coded state. -/
def scMake (l : Program X (List (LineLetter N)) xb (wordBits N)) (d : Program X (List (ℕ × Bool)) xb pairsBits)
    (i : Program X (List (ℕ × Bool)) xb pairsBits) (g : Program X (List (GroupCode M)) xb (codesBits M)) :
    Program X (SCode N M) xb (scodeBits N M) :=
  l.fanout (d.fanout (i.fanout g))
/-- Append group codes. -/
def scEmit (s : Program X (SCode N M) xb (scodeBits N M)) (gs : Program X (List (GroupCode M)) xb (codesBits M)) :
    Program X (SCode N M) xb (scodeBits N M) :=
  scMake (scLines s) (scDone s) (scItems s) ((appendFramedList (groupCodeBits M)).comp ((scGroups s).fanout gs))
/-- Replace the item codes. -/
def scSetItems (s : Program X (SCode N M) xb (scodeBits N M)) (i : Program X (List (ℕ × Bool)) xb pairsBits) :
    Program X (SCode N M) xb (scodeBits N M) :=
  scMake (scLines s) (scDone s) i (scGroups s)
/-- A guarded group code at a position with a role index. -/
def gcGuarded (pos : Program X ℕ xb natBitEncoding) (r : Program X (Fin M) xb (finBitEncoding M)) :
    Program X (GroupCode M) xb (groupCodeBits M) :=
  (constant xb boolBitEncoding true).fanout (pos.fanout r)
/-- One code as a list. -/
def gcOne (g : Program X (GroupCode M) xb (groupCodeBits M)) : Program X (List (GroupCode M)) xb (codesBits M) :=
  (singletonFramedList (groupCodeBits M)).comp g
/-- Two codes as a list. -/
def gcTwo (g h : Program X (GroupCode M) xb (groupCodeBits M)) : Program X (List (GroupCode M)) xb (codesBits M) :=
  (consFramedList (groupCodeBits M)).comp (g.fanout (gcOne h))
/-- Select between two coded states. -/
def scSelect (b : Program X Bool xb boolBitEncoding) (s t : Program X (SCode N M) xb (scodeBits N M)) :
    Program X (SCode N M) xb (scodeBits N M) :=
  (selectByBool (scodeBits N M)).comp (b.fanout (s.fanout t))

variable (s : Program X (SCode N M) xb (scodeBits N M)) (x : X)

/-- The lines projection program returns the lines of the scan state. -/
@[simp] theorem scLines_run : (scLines s).run x = (s.run x).1 := rfl
/-- The `done` projection program returns the done list of the scan state. -/
@[simp] theorem scDone_run : (scDone s).run x = (s.run x).2.1 := rfl
/-- The items projection program returns the items of the scan state. -/
@[simp] theorem scItems_run : (scItems s).run x = (s.run x).2.2.1 := rfl
/-- The `groups` projection program returns the group list of the scan state. -/
@[simp] theorem scGroups_run : (scGroups s).run x = (s.run x).2.2.2 := rfl
/-- The focus program returns the number of lines and done legs. -/
@[simp] theorem scFocus_run : (scFocus s).run x = (s.run x).1.length + (s.run x).2.1.length := by
  simp [scFocus]
/-- The scan state constructor program assembles its components. -/
@[simp] theorem scMake_run (l : Program X (List (LineLetter N)) xb (wordBits N)) (d : Program X (List (ℕ × Bool)) xb pairsBits)
    (i : Program X (List (ℕ × Bool)) xb pairsBits) (g : Program X (List (GroupCode M)) xb (codesBits M)) :
    (scMake l d i g).run x = (l.run x, d.run x, i.run x, g.run x) := rfl
/-- The emit program appends the given groups to the scan state. -/
@[simp] theorem scEmit_run (gs : Program X (List (GroupCode M)) xb (codesBits M)) :
    (scEmit s gs).run x = ((s.run x).1, (s.run x).2.1, (s.run x).2.2.1, (s.run x).2.2.2 ++ gs.run x) := by
  simp [scEmit]
/-- Running `scSetItems s i` returns the scan state computed by `s` with its items replaced by the
    output of `i`. -/
@[simp] theorem scSetItems_run (i : Program X (List (ℕ × Bool)) xb pairsBits) :
    (scSetItems s i).run x = ((s.run x).1, (s.run x).2.1, i.run x, (s.run x).2.2.2) := by
  simp [scSetItems]
/-- Running `gcGuarded pos r` returns the guarded group code `(true, pos.run x, r.run x)`. -/
@[simp] theorem gcGuarded_run (pos : Program X ℕ xb natBitEncoding) (r : Program X (Fin M) xb (finBitEncoding M)) :
    (gcGuarded pos r).run x = (true, pos.run x, r.run x) := rfl
/-- Running `gcOne g` returns the one-element list holding the group code computed by `g`. -/
@[simp] theorem gcOne_run (g : Program X (GroupCode M) xb (groupCodeBits M)) : (gcOne g).run x = [g.run x] := by
  simp [gcOne]
/-- Running `gcTwo g h` returns the two-element list of the group codes computed by `g` and `h`, in
    that order. -/
@[simp] theorem gcTwo_run (g h : Program X (GroupCode M) xb (groupCodeBits M)) :
    (gcTwo g h).run x = [g.run x, h.run x] := by
  simp [gcTwo]
/-- The selection program runs the first or the second program according to the test. -/
@[simp] theorem scSelect_run (b : Program X Bool xb boolBitEncoding) (t : Program X (SCode N M) xb (scodeBits N M)) :
    (scSelect b s t).run x = if b.run x then s.run x else t.run x := by
  simp [scSelect]

end Comb

/-! ## Bringing a line -/

/-- Zipping a list with its indices is mapping with the index. -/
theorem zipIdx_eq_mapIdx {α : Type} (l : List α) : l.zipIdx = l.mapIdx fun i a => (a, i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

/-- The exchange groups of a line across the done legs, as codes. -/
def exchClient : Program ((LineLetter N × ℕ) × (ℕ × (ℕ × Bool))) (GroupCode M)
    (prodBitEncoding (prodBitEncoding (lineBits N) natBitEncoding)
      (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))) (groupCodeBits M) := by
  let r := projectFirst (prodBitEncoding (lineBits N) natBitEncoding)
    (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))
  let e := projectSecond (prodBitEncoding (lineBits N) natBitEncoding)
    (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))
  let ℓ := (projectFirst (lineBits N) natBitEncoding).comp r
  let base := (projectSecond (lineBits N) natBitEncoding).comp r
  let i := (projectFirst natBitEncoding _).comp e
  let o := (projectSecond natBitEncoding boolBitEncoding).comp ((projectSecond natBitEncoding _).comp e)
  exact (constant _ boolBitEncoding true).fanout ((add.comp (base.fanout i)).fanout
    ((ofFiniteDomain (prodBitEncoding (lineBits N) boolBitEncoding) (finBitEncoding M)
      (fun p : LineLetter N × Bool => roleCode (.exch p.1 p.2))).comp (ℓ.fanout o)))

/-- `bringLine` on coded states. -/
def bringLineProgram : Program (SCode N M) (SCode N M) (scodeBits N M) (scodeBits N M) := by
  let s := Program.identity (scodeBits N M)
  let n := (lengthFramedList (lineBits N)).comp (scLines s)
  let ok := lessThan.comp ((constant _ natBitEncoding 0).fanout n)
  let base := subtract.comp (n.fanout (constant _ natBitEncoding 1))
  let ℓ := (selectFramedListGetD (lineBits N) (lineDefault hN)).comp (base.fanout (scLines s))
  let ex := (retainedWordRow (exchClient roleCode)).comp ((ℓ.fanout base).fanout
    ((enumerateFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scDone s)))
  exact scSelect ok (scMake ((dropLastFramedList (lineBits N)).comp (scLines s)) (scDone s) (scItems s)
    ((appendFramedList (groupCodeBits M)).comp ((scGroups s).fanout ex))) s

/-- The bring-line program brings the last line into focus. -/
theorem bringLineProgram_run (st : ScanState N W) :
    (bringLineProgram hN roleCode).run (encS roleCode st) = encS roleCode st.bringLine := by
  obtain ⟨lines, done, items, groups⟩ := st
  simp only [bringLineProgram, scSelect_run, scMake_run, Program.comp_run, Program.fanout_run,
    Program.identity_run, scLines_run, scDone_run, scItems_run, scGroups_run, lessThan_run,
    lengthFramedList_run, constant_run, subtract_run, selectFramedListGetD_run, retainedWordRow_run,
    enumerateFramedList_run, dropLastFramedList_run, appendFramedList_run, encS, ScanState.bringLine]
  rcases List.eq_nil_or_concat lines with h | ⟨L, b, rfl⟩
  · subst h; simp
  · simp only [exchClient]
    simp [zipIdx_eq_mapIdx]
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [encodeGroup]

/-! ## The centre event -/

/-- Bits of the input of a centre event: context, coded state, vertex, leg index, closing. -/
abbrev ciBits (N M : ℕ) : BitEncoding ((WCtx × SCode N M) × (ℕ × (ℕ × Bool))) :=
  prodBitEncoding (prodBitEncoding wctxBits (scodeBits N M))
    (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))

section Centre

abbrev CompilerScanPrograms.CI (N M : ℕ) := (WCtx × SCode N M) × (ℕ × (ℕ × Bool))
open CompilerScanPrograms

/-- The context. -/
def ciCtx : Program (CI N M) WCtx (ciBits N M) wctxBits :=
  (projectFirst wctxBits (scodeBits N M)).comp (projectFirst _ _)
/-- The coded state. -/
def ciState : Program (CI N M) (SCode N M) (ciBits N M) (scodeBits N M) :=
  (projectSecond wctxBits (scodeBits N M)).comp (projectFirst _ _)
/-- The vertex. -/
def ciU : Program (CI N M) ℕ (ciBits N M) natBitEncoding :=
  (projectFirst natBitEncoding _).comp (projectSecond (prodBitEncoding wctxBits (scodeBits N M)) _)
/-- The leg index. -/
def ciI : Program (CI N M) ℕ (ciBits N M) natBitEncoding :=
  (projectFirst natBitEncoding boolBitEncoding).comp ((projectSecond natBitEncoding _).comp
    (projectSecond (prodBitEncoding wctxBits (scodeBits N M)) _))
/-- Closing. -/
def ciCl : Program (CI N M) Bool (ciBits N M) boolBitEncoding :=
  (projectSecond natBitEncoding boolBitEncoding).comp ((projectSecond natBitEncoding _).comp
    (projectSecond (prodBitEncoding wctxBits (scodeBits N M)) _))

/-- The context projection of the centre event input. -/
@[simp] theorem ciCtx_run (c : WCtx) (sc : SCode N M) (u i : ℕ) (b : Bool) : ciCtx.run ((c, sc), (u, i, b)) = c := rfl
/-- The state projection of the centre event input. -/
@[simp] theorem ciState_run (c : WCtx) (sc : SCode N M) (u i : ℕ) (b : Bool) :
    ciState.run ((c, sc), (u, i, b)) = sc := rfl
/-- The vertex projection of the centre event input. -/
@[simp] theorem ciU_run (c : WCtx) (sc : SCode N M) (u i : ℕ) (b : Bool) : ciU.run ((c, sc), (u, i, b)) = u := rfl
/-- The leg projection of the centre event input. -/
@[simp] theorem ciI_run (c : WCtx) (sc : SCode N M) (u i : ℕ) (b : Bool) : ciI.run ((c, sc), (u, i, b)) = i := rfl
/-- The closing flag projection of the centre event input. -/
@[simp] theorem ciCl_run (c : WCtx) (sc : SCode N M) (u i : ℕ) (b : Bool) : ciCl.run ((c, sc), (u, i, b)) = b := rfl

/-- The degree of the vertex. -/
def ciDeg : Program (CI N M) ℕ (ciBits N M) natBitEncoding := degreeAtProgram.comp (ciU.fanout ciCtx)
/-- The number of legs of the vertex. -/
def ciLc : Program (CI N M) ℕ (ciBits N M) natBitEncoding := legCountProgram.comp (ciU.fanout ciCtx)

/-- `EvenDue`. -/
def evenDueProgram : Program (CI N M) Bool (ciBits N M) boolBitEncoding := by
  let notB := ofFiniteDomain boolBitEncoding boolBitEncoding (!·)
  let eq := fun (a : Program (CI N M) ℕ (ciBits N M) natBitEncoding) (b : ℕ) =>
    equal.comp (a.fanout (constant (ciBits N M) natBitEncoding b))
  let sel := fun (c x y : Program (CI N M) Bool (ciBits N M) boolBitEncoding) =>
    (selectByBool boolBitEncoding).comp (c.fanout (x.fanout y))
  exact andBoolProgram.comp ((notB.comp (parity.comp ciDeg)).fanout
    (sel ciCl (lessThan.comp (ciLc.fanout (constant _ natBitEncoding 2)))
      (sel (eq ciU 0) (eq ciI 0) (eq ciI 1))))

/-- The even-due program decides whether an even weight is due at a centre event: it returns
    `decide (EvenDue steps u i b)`. -/
theorem evenDueProgram_run (steps : List WalkStep) (sc : SCode N M) (u i : ℕ) (b : Bool) :
    evenDueProgram.run ((wctxOf steps, sc), (u, i, b)) = decide (EvenDue steps u i b) := by
  simp only [evenDueProgram, ciDeg, ciLc, Program.comp_run, Program.fanout_run, andBoolProgram_run,
    ofFiniteDomain_run, parity_run, selectByBool_run, lessThan_run, equal_run, constant_run, ciU_run,
    ciI_run, ciCl_run, ciCtx_run, degreeAtProgram_run, legCountProgram_run, EvenDue]
  rcases Nat.mod_two_eq_zero_or_one (degreeAt steps u) with h | h <;> simp only [h] <;>
    cases b <;> by_cases hu : u = 0 <;> simp [hu]

/-- `centreFirst` on coded states. -/
def centreFirstProgram : Program (CI N M) (SCode N M) (ciBits N M) (scodeBits N M) := by
  let deg : Program (CI N M) ℕ (ciBits N M) natBitEncoding := ciDeg
  let st' := (bringLineProgram hN roleCode).comp ciState
  let r := (ofFiniteDomain (finBitEncoding N) (finBitEncoding M) (fun r : Fin N => roleCode (.evenField r))).comp
    ((residueProgram hN).comp deg)
  exact scSelect evenDueProgram (scEmit st' (gcOne (gcGuarded (scFocus st') r))) ciState

/-- Running the centre-first program on an encoded scan state returns the encoding of the state
    after the first part `centreFirst` of the centre event. -/
theorem centreFirstProgram_run (steps : List WalkStep) (st : ScanState N W) (u i : ℕ) (b : Bool) :
    (centreFirstProgram hN roleCode).run ((wctxOf steps, encS roleCode st), (u, i, b)) =
      encS roleCode (centreFirst hN steps u i b st) := by
  simp only [centreFirstProgram, scSelect_run, scEmit_run, gcOne_run, gcGuarded_run, scFocus_run,
    Program.comp_run, Program.fanout_run, ofFiniteDomain_run, residueProgram_run, ciDeg, ciState_run,
    ciU_run, ciCtx_run, degreeAtProgram_run, bringLineProgram_run, evenDueProgram_run, centreFirst]
  by_cases h : EvenDue steps u i b
  · simp only [h, decide_true, ↓reduceIte]
    simp [encS, encodeGroup, ScanState.focus]
  · simp [h]

/-- `centreEvent` on coded states. -/
def centreEventProgram : Program (CI N M) (SCode N M) (ciBits N M) (scodeBits N M) := by
  let deg : Program (CI N M) ℕ (ciBits N M) natBitEncoding := ciDeg
  let lc : Program (CI N M) ℕ (ciBits N M) natBitEncoding := ciLc
  let U : Program (CI N M) ℕ (ciBits N M) natBitEncoding := ciU
  let I : Program (CI N M) ℕ (ciBits N M) natBitEncoding := ciI
  let C : Program (CI N M) WCtx (ciBits N M) wctxBits := ciCtx
  let Cl : Program (CI N M) Bool (ciBits N M) boolBitEncoding := ciCl
  let st1 := centreFirstProgram hN roleCode
  let f1 := scFocus st1
  let counit := gcGuarded f1 (constant (ciBits N M) (finBitEncoding M) (roleCode .counit))
  let closingRes := scSetItems (scEmit st1 (gcOne counit))
    ((dropFirstFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scItems st1))
  let lp := legPosProgram.comp ((U.fanout I).fanout C)
  let o := outNProgram.comp (lp.fanout C)
  let notO := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp o
  let twoLe := lessThan.comp ((constant _ natBitEncoding 1).fanout (subtract.comp (lc.fanout I)))
  let cupR := (ofFiniteDomain boolBitEncoding (finBitEncoding M) (fun o : Bool => roleCode (.cup o))).comp o
  let legItem := fun (b : Program (CI N M) Bool (ciBits N M) boolBitEncoding) =>
    (constant (ciBits N M) natBitEncoding 0).fanout b
  let pairRes := scSetItems (scEmit st1 (gcTwo (gcGuarded f1 (constant _ (finBitEncoding M) (roleCode .copy)))
      (gcGuarded f1 cupR)))
    ((consFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp ((legItem o).fanout
      ((consFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp ((legItem notO).fanout (scItems st1)))))
  let st2 := (bringLineProgram hN roleCode).comp st1
  let oddR := (ofFiniteDomain (prodBitEncoding (finBitEncoding N) boolBitEncoding) (finBitEncoding M)
    (fun p : Fin N × Bool => roleCode (.oddField p.1 p.2))).comp (((residueProgram hN).comp deg).fanout o)
  let oddRes := scSetItems (scEmit st2 (gcOne (gcGuarded (scFocus st2) oddR)))
    ((consFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp ((legItem o).fanout
      ((dropFirstFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scItems st2))))
  exact scSelect Cl closingRes (scSelect twoLe pairRes oddRes)

/-- The centre event program performs a centre event on the encoded scan state. -/
theorem centreEventProgram_run (steps : List WalkStep) (st : ScanState N W) (u i : ℕ) (b : Bool) :
    (centreEventProgram hN roleCode).run ((wctxOf steps, encS roleCode st), (u, i, b)) =
      encS roleCode (centreEvent hN steps u i b st) := by
  have hl : legPos steps u i ≤ steps.length := legPos_le steps u i
  rw [centreEvent_eq]
  simp only [centreEventProgram, scSelect_run, scEmit_run, scSetItems_run, gcOne_run, gcTwo_run,
    gcGuarded_run, scFocus_run, scItems_run, Program.comp_run, Program.fanout_run, ofFiniteDomain_run,
    residueProgram_run, ciDeg, ciLc, ciU_run, ciI_run, ciCl_run, ciCtx_run,
    degreeAtProgram_run, legCountProgram_run, legPosProgram_run, constant_run, lessThan_run, subtract_run,
    consFramedList_run, dropFirstFramedList_run, centreFirstProgram_run, bringLineProgram_run]
  rw [outNProgram_run steps _ hl]
  cases b
  · by_cases h2 : 2 ≤ legCount steps u - i
    · simp only [show 1 < legCount steps u - i by omega, decide_true, h2, ↓reduceIte]
      simp [encS, encodeGroup, ScanState.focus, ScanState.emit, itemCode]
    · simp only [show ¬ 1 < legCount steps u - i by omega, decide_false, h2, ↓reduceIte]
      simp [encS, encodeGroup, ScanState.focus, itemCode, List.map_tail]
  · simp [encS, encodeGroup, ScanState.focus, ScanState.emit, List.map_tail]

end Centre

/-! ## One step of the scan -/

/-- Bits of the scan state with its context. -/
abbrev sstBits (N M : ℕ) : BitEncoding (WCtx × SCode N M) := prodBitEncoding wctxBits (scodeBits N M)

section Step

abbrev CompilerScanPrograms.SI (N M : ℕ) := (WCtx × SCode N M) × ℕ
open CompilerScanPrograms
abbrev siBits (N M : ℕ) : BitEncoding (SI N M) := prodBitEncoding (sstBits N M) natBitEncoding

/-- The items start with the centre of `u` iff their codes start with the code of that centre. -/
theorem head_centre_iff (items : List Item) (u : ℕ) :
    items.head? = some (Item.centre u) ↔ (items.map itemCode)[0]?.getD (0, false) = (u + 1, false) := by
  cases items with
  | nil => simp
  | cons a rest => cases a <;> simp [itemCode]

/-- The bring-line program commutes with emitting a group. -/
theorem bringLineProgram_run_emit (st : ScanState N W) (p : ℕ) (r : Fin M) :
    (bringLineProgram hN roleCode).run ((encS roleCode st).1, (encS roleCode st).2.1, (encS roleCode st).2.2.1,
      (encS roleCode st).2.2.2 ++ [(true, p, r)]) =
      encS roleCode ({ st with groups := st.groups ++ [Group.guarded p (roleCode.symm r)] }.bringLine) := by
  rw [← bringLineProgram_run hN roleCode]
  congr 1
  simp [encS, encodeGroup]

/-- `scanStep` on coded states. -/
def scanStepProgram : Program (SI N M) (SCode N M) (siBits N M) (scodeBits N M) := by
  let I := siBits N M
  let C : Program (SI N M) WCtx I wctxBits := (projectFirst wctxBits (scodeBits N M)).comp (projectFirst _ _)
  let S : Program (SI N M) (SCode N M) I (scodeBits N M) :=
    (projectSecond wctxBits (scodeBits N M)).comp (projectFirst _ _)
  let k : Program (SI N M) ℕ I natBitEncoding := projectSecond _ _
  let kc := k.fanout C
  let u := kVert.comp kc
  let t := (projectFirst natBitEncoding natBitEncoding).comp (kStep.comp kc)
  let e := (projectSecond natBitEncoding natBitEncoding).comp (kStep.comp kc)
  let isT := fun (n : ℕ) => equal.comp (t.fanout (constant I natBitEncoding n))
  let deg := degreeAtProgram.comp (u.fanout C)
  let even := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp (parity.comp deg)
  let ce := fun (uu ii : Program (SI N M) ℕ I natBitEncoding) (cl : Bool) (st : Program (SI N M) (SCode N M) I (scodeBits N M)) =>
    (centreEventProgram hN roleCode).comp ((C.fanout st).fanout (uu.fanout (ii.fanout (constant I boolBitEncoding cl))))
  let upRes := scSelect even (ce u (constant I natBitEncoding 0) true S) S
  let headC := (selectFramedListGetD (prodBitEncoding natBitEncoding boolBitEncoding) (0, false)).comp
    ((constant I natBitEncoding 0).fanout (scItems S))
  let isCentre := andBoolProgram.comp ((equal.comp (((projectFirst natBitEncoding boolBitEncoding).comp headC).fanout
    (successor.comp u))).fanout ((ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
      ((projectSecond natBitEncoding boolBitEncoding).comp headC)))
  let st1 := scSelect isCentre (ce u (legIndexProgram.comp kc) false S) S
  let o := outNProgram.comp kc
  let edgeG := gcOne (gcGuarded (scFocus st1) ((ofFiniteDomain boolBitEncoding (finBitEncoding M)
    (fun o : Bool => roleCode (.edge o))).comp o))
  let st2a := scSelect o (scEmit st1 edgeG) st1
  let offRes := scMake (scLines st2a) ((appendFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp
      ((scDone st2a).fanout ((singletonFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (e.fanout o))))
    ((dropFirstFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scItems st2a)) (scGroups st2a)
  let st2 := scEmit st1 edgeG
  let c := childAtProgram.comp kc
  let lcc := legCountProgram.comp (c.fanout C)
  let st3 := (bringLineProgram hN roleCode).comp st2
  let leafR := (ofFiniteDomain (prodBitEncoding (finBitEncoding N) boolBitEncoding) (finBitEncoding M)
    (fun p : Fin N × Bool => roleCode (.oddLeaf p.1 p.2))).comp
      (((residueProgram hN).comp (degreeAtProgram.comp (c.fanout C))).fanout o)
  let leafRes := scSetItems (scEmit st3 (gcOne (gcGuarded (scFocus st3) leafR)))
    ((dropFirstFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scItems st3))
  let splitR := (ofFiniteDomain boolBitEncoding (finBitEncoding M) (fun o : Bool => roleCode (.split o))).comp o
  let splitRes := scSetItems (scEmit st2 (gcOne (gcGuarded (scFocus st2) splitR)))
    ((consFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp
      (((constant I natBitEncoding 0).fanout o).fanout ((consFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp
        (((successor.comp c).fanout (constant I boolBitEncoding false)).fanout
          ((dropFirstFramedList (prodBitEncoding natBitEncoding boolBitEncoding)).comp (scItems st2))))))
  let downRes := scSelect (equal.comp (lcc.fanout (constant I natBitEncoding 0))) leafRes splitRes
  exact scSelect (isT 1) upRes (scSelect (isT 2) offRes downRes)

/-- The scan step program performs one scan step on the encoded scan state. -/
theorem scanStepProgram_run (steps : List WalkStep) (st : ScanState N W) (k : ℕ) (hk : k ≤ steps.length) :
    (scanStepProgram hN roleCode).run ((wctxOf steps, encS roleCode st), k) =
      encS roleCode (scanStep hN steps st k) := by
  have hc : (wctxOf steps).1 = steps := rfl
  have hv : (wctxOf steps).2.getD k 0 = vertexAt steps k := rfl
  simp only [scanStepProgram, scSelect_run, scEmit_run, scSetItems_run, scMake_run, gcOne_run, gcGuarded_run,
    scFocus_run, scItems_run, scLines_run, scDone_run, scGroups_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, kVert_run, kStep_run, equal_run, constant_run, ofFiniteDomain_run,
    parity_run, degreeAtProgram_run, legCountProgram_run, selectFramedListGetD_run, andBoolProgram_run,
    successor_run, appendFramedList_run, singletonFramedList_run, dropFirstFramedList_run, consFramedList_run,
    residueProgram_run, hv, centreEventProgram_run]
  rw [childAtProgram_run steps k hk, legIndexProgram_run steps k hk, outNProgram_run steps k hk]
  unfold scanStep
  have ht : (steps.getD k (0, 0)).1 = tagAt steps k := rfl
  have he : (steps.getD k (0, 0)).2 = edgeAt steps k := rfl
  rw [hc, ht, he]
  by_cases h1 : tagAt steps k = 1
  · simp only [h1, decide_true, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (degreeAt steps (vertexAt steps k)) with h | h <;> simp [h]
  · simp only [h1, decide_false, ↓reduceIte, Bool.false_eq_true]
    have hhead : (decide (((encS roleCode st).2.2.1[0]?.getD (0, false)).1 = vertexAt steps k + 1) &&
        !((encS roleCode st).2.2.1[0]?.getD (0, false)).2) =
          decide (st.items.head? = some (Item.centre (vertexAt steps k))) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, head_centre_iff]
      simp only [encS]
      rcases (st.items.map itemCode)[0]?.getD (0, false) with ⟨a, b⟩
      cases b <;> simp
    rw [hhead]
    have hst1 : (if decide (st.items.head? = some (Item.centre (vertexAt steps k))) = true then
        encS roleCode (centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st) else encS roleCode st) =
        encS roleCode (if st.items.head? = some (Item.centre (vertexAt steps k)) then
          centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) := by
      split_ifs <;> simp_all
    rw [hst1]
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
      centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = S1
    by_cases h2 : tagAt steps k = 2
    · simp only [h2, decide_true, ↓reduceIte]
      cases outN steps k <;> simp [encS, ScanState.emit, ScanState.focus, encodeGroup, List.map_tail]
    · simp only [h2, decide_false, ↓reduceIte, Bool.false_eq_true]
      rw [bringLineProgram_run_emit]
      by_cases h0 : legCount steps (childAt steps k) = 0
      · simp [h0, encS, ScanState.emit, ScanState.focus, encodeGroup, List.map_tail]
      · simp [h0, encS, ScanState.emit, ScanState.focus, encodeGroup, List.map_tail, itemCode]

end Step

end SymPlGH.Evaluation.Ordinary.TypedRecord
