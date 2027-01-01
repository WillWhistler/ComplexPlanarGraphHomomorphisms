module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueShift
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysProgram
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The bit program with the offsets of the paths, costed

Lemma 17.27 (Clifford summands) and Lemma 17.27 (the cost of a complete
entry is polynomial). From a context and printed bit data, `qBitShiftP` prints the equations of a potential of the
offsets and of the fixed twists of the endpoints (`potRowsProgram`), solves them with the costed solver, returns zero without
a solution, and otherwise prints the bit data with offsets (`skelShiftProgram`), prints its bit system at a program of local
tables of the offset codes (`qSysProgram`), runs the bit program `qBitOfSystem`, multiplies its phase by the fixed
root of the codes of the offset occurrences and negates those codes. It computes the bit computation with offsets
(`qBitShiftProgram_run`), so it is the bit program of `qValueL_of_skelShift`. The tables of the offset codes may be two
table programs (`tbl2SelProgram`) or the
shifted tables of one (`tblShiftProgram`, `qBitShiftP_tblShift_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Evaluation.Ordinary LabelProp Strand PlanarCounting.Statement
open scoped BigOperators

abbrev N_qBitShiftProgram := natBitEncoding
abbrev U_qBitShiftProgram := unaryNatBitEncoding
abbrev B_qBitShiftProgram := boolBitEncoding
abbrev Bits_qBitShiftProgram := listBitEncoding boolBitEncoding
abbrev NL_qBitShiftProgram := listBitEncoding natBitEncoding
abbrev QBitShiftProgram.F2 := finBitEncoding 2
open QBitShiftProgram
abbrev F4_qBitShiftProgram := finBitEncoding 4
abbrev Row_qBitShiftProgram := prodBitEncoding Bits_qBitShiftProgram B_qBitShiftProgram
abbrev RowsE_qBitShiftProgram := listBitEncoding Row_qBitShiftProgram
/-- Bits of the offsets of the port slots of an occurrence. -/
abbrev qOffBits : BitEncoding (List (Option (Fin 2))) := listBitEncoding (optionBitEncoding (finBitEncoding 2))
abbrev QBitShiftProgram.CS := listBitEncoding F2

/-! ## The shifted local table -/

/-- The finite-domain program computes the function. -/
theorem ofFiniteDomain_run' {α β : Type} [Fintype α] (ia : BitEncoding α) (ib : BitEncoding β) (f : α → β) :
    (ofFiniteDomain ia ib f).run = f := rfl

/-- The sum of a linear coefficient and twice an attachment bit. -/
def att2 (p : Fin 4 × Bool) : Fin 4 := p.1 + if p.2 then 2 else 0

/-- **The linear coefficients plus twice an attachment row, costed.** -/
def addAttProgram : Program (List (Fin 4) × List Bool) (List (Fin 4)) (prodBitEncoding (listBitEncoding F4_qBitShiftProgram) Bits_qBitShiftProgram)
    (listBitEncoding F4_qBitShiftProgram) := by
  let I := prodBitEncoding (listBitEncoding F4_qBitShiftProgram) Bits_qBitShiftProgram
  let ls := projectFirst (listBitEncoding F4_qBitShiftProgram) Bits_qBitShiftProgram
  let bs := projectSecond (listBitEncoding F4_qBitShiftProgram) Bits_qBitShiftProgram
  let short := lessThan.comp (((lengthFramedList F4_qBitShiftProgram).comp ls).fanout ((lengthFramedList B_qBitShiftProgram).comp bs))
  let a2 : Program (Fin 4 × Bool) (Fin 4) (prodBitEncoding F4_qBitShiftProgram B_qBitShiftProgram) F4_qBitShiftProgram := ofFiniteDomain _ F4_qBitShiftProgram att2
  let a2' : Program (Bool × Fin 4) (Fin 4) (prodBitEncoding B_qBitShiftProgram F4_qBitShiftProgram) F4_qBitShiftProgram :=
    ofFiniteDomain _ F4_qBitShiftProgram fun p : Bool × Fin 4 => att2 (p.2, p.1)
  let viaB := (mapFramedList a2').comp ((zipFramedListsWithDefault B_qBitShiftProgram F4_qBitShiftProgram 0).comp (bs.fanout ls))
  let viaL := (mapFramedList a2).comp ((zipFramedListsWithDefault F4_qBitShiftProgram B_qBitShiftProgram false).comp (ls.fanout bs))
  exact (selectByBool (listBitEncoding F4_qBitShiftProgram)).comp (short.fanout (viaB.fanout viaL))

abbrev Q5_qBitShiftProgram := prodBitEncoding (listBitEncoding (prodBitEncoding N_qBitShiftProgram N_qBitShiftProgram)) F4_qBitShiftProgram
abbrev Q4_qBitShiftProgram := prodBitEncoding (listBitEncoding F4_qBitShiftProgram) Q5_qBitShiftProgram
abbrev Q3_qBitShiftProgram := prodBitEncoding F4_qBitShiftProgram Q4_qBitShiftProgram
abbrev Q2_qBitShiftProgram := prodBitEncoding Bits_qBitShiftProgram Q3_qBitShiftProgram

/-- **The shifted local table, costed.** -/
def shiftLocalProgram : Program QLocal QLocal qLocalBits qLocalBits := by
  let t := Program.identity qLocalBits
  let rows := (projectFirst RowsE_qBitShiftProgram Q2_qBitShiftProgram).comp t
  let q2 := (projectSecond RowsE_qBitShiftProgram Q2_qBitShiftProgram).comp t
  let att := (projectFirst Bits_qBitShiftProgram Q3_qBitShiftProgram).comp q2
  let q3 := (projectSecond Bits_qBitShiftProgram Q3_qBitShiftProgram).comp q2
  let c := (projectFirst F4_qBitShiftProgram Q4_qBitShiftProgram).comp q3
  let q4 := (projectSecond F4_qBitShiftProgram Q4_qBitShiftProgram).comp q3
  let lin := (projectFirst (listBitEncoding F4_qBitShiftProgram) Q5_qBitShiftProgram).comp q4
  let q5 := (projectSecond (listBitEncoding F4_qBitShiftProgram) Q5_qBitShiftProgram).comp q4
  let quad := (projectFirst (listBitEncoding (prodBitEncoding N_qBitShiftProgram N_qBitShiftProgram)) F4_qBitShiftProgram).comp q5
  let κ := (projectSecond (listBitEncoding (prodBitEncoding N_qBitShiftProgram N_qBitShiftProgram)) F4_qBitShiftProgram).comp q5
  let c' := (ofFiniteDomain (prodBitEncoding F4_qBitShiftProgram F4_qBitShiftProgram) F4_qBitShiftProgram fun p : Fin 4 × Fin 4 => p.1 + p.2).comp (c.fanout κ)
  let κ' := (ofFiniteDomain F4_qBitShiftProgram F4_qBitShiftProgram fun x : Fin 4 => -x).comp κ
  exact rows.fanout (att.fanout (c'.fanout ((addAttProgram.comp (lin.fanout att)).fanout (quad.fanout κ'))))

variable {Ctx Oc : Type} (cb : BitEncoding Ctx) (ob : BitEncoding Oc)
  (tblP : Program (Ctx × Oc) QLocal (prodBitEncoding cb ob) qLocalBits)
  (tbl2P : Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2)) qLocalBits)
  (offP : Program Oc (List (Option (Fin 2))) ob qOffBits)
  (pinP : Program Oc (Option (Fin 2)) ob (optionBitEncoding (finBitEncoding 2)))

/-- **The local tables at offset codes, costed**: the shifted table at the offset `1`. -/
def tblShiftProgram : Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2)) qLocalBits := by
  let c := projectFirst cb (prodBitEncoding ob F2)
  let os := projectSecond cb (prodBitEncoding ob F2)
  let tb := tblP.comp (c.fanout ((projectFirst ob F2).comp os))
  let flag := (ofFiniteDomain F2 B_qBitShiftProgram fun f : Fin 2 => decide (f = 1)).comp ((projectSecond ob F2).comp os)
  exact (selectByBool qLocalBits).comp (flag.fanout ((shiftLocalProgram.comp tb).fanout tb))

/-- **The local tables at offset codes from two table programs, costed**: the second at the offset `1`. -/
def tbl2SelProgram (t0 t1 : Program (Ctx × Oc) QLocal (prodBitEncoding cb ob) qLocalBits) :
    Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2)) qLocalBits := by
  let c := projectFirst cb (prodBitEncoding ob F2)
  let os := projectSecond cb (prodBitEncoding ob F2)
  let co := c.fanout ((projectFirst ob F2).comp os)
  let flag := (ofFiniteDomain F2 B_qBitShiftProgram fun f : Fin 2 => decide (f = 1)).comp ((projectSecond ob F2).comp os)
  exact (selectByBool qLocalBits).comp (flag.fanout ((t1.comp co).fanout (t0.comp co)))

/-- The two-table selection program runs the table selected by the bit. -/
theorem tbl2SelProgram_run (t0 t1 : Program (Ctx × Oc) QLocal (prodBitEncoding cb ob) qLocalBits) (c : Ctx)
    (os : Oc × Fin 2) :
    (tbl2SelProgram cb ob t0 t1).run (c, os) = if os.2 = 1 then t1.run (c, os.1) else t0.run (c, os.1) := by
  by_cases h : os.2 = 1 <;> simp [tbl2SelProgram, h]

/-! ## The equations of a potential -/

/-- `filterMap` over a padded zip ignores the padding. -/
theorem filterMap_zip_default {γ : Type} (g : ℕ × Option (Fin 2) → Option γ) (hg : ∀ v, g (v, none) = none) :
    ∀ (l : List ℕ) (m : List (Option (Fin 2))),
      ((l.mapIdx fun k v => (v, m[k]?.getD none)).map g).filterMap id = (l.zip m).filterMap g
  | [], _ => rfl
  | v :: l, [] => by
    rw [List.zip_nil_right, List.filterMap_nil, List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_mapIdx.1 hy
    simp [hg]
  | v :: l, f :: m => by
    rw [List.mapIdx_cons, List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filterMap_cons]
    have := filterMap_zip_default g hg l m
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, id] at this ⊢
    rw [this]

/-- The row of one sector slot: the variable `v` plus the variable `i` of the occurrence is the offset, if any. -/
def potRowOf (W i : ℕ) (vf : ℕ × Option (Fin 2)) : Option BoolParityRow :=
  vf.2.map fun f => (scatter W [vf.1, i] [true, true], decide (f = 1))

/-- The row of one sector slot, costed. -/
def potRowClient : Program ((ℕ × ℕ) × (ℕ × Option (Fin 2))) (Option BoolParityRow)
    (prodBitEncoding (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (optionBitEncoding F2))) (optionBitEncoding Row_qBitShiftProgram) := by
  let I := prodBitEncoding (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (optionBitEncoding F2))
  let Wi := projectFirst (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (optionBitEncoding F2))
  let vf := projectSecond (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (optionBitEncoding F2))
  let W := (projectFirst U_qBitShiftProgram N_qBitShiftProgram).comp Wi
  let i := (projectSecond U_qBitShiftProgram N_qBitShiftProgram).comp Wi
  let v := (projectFirst N_qBitShiftProgram (optionBitEncoding F2)).comp vf
  let of := (projectSecond N_qBitShiftProgram (optionBitEncoding F2)).comp vf
  let ids := (consFramedList N_qBitShiftProgram).comp (v.fanout ((singletonFramedList N_qBitShiftProgram).comp i))
  let row := (scatterProgram.comp ((W.fanout ids).fanout (constant I Bits_qBitShiftProgram [true, true]))).fanout
    ((ofFiniteDomain F2 B_qBitShiftProgram fun f : Fin 2 => decide (f = 1)).comp ((optionGetD F2 0).comp of))
  exact (selectByBool (optionBitEncoding Row_qBitShiftProgram)).comp (((optionIsSome F2).comp of).fanout
    (((optionSome Row_qBitShiftProgram).comp row).fanout (constant I (optionBitEncoding Row_qBitShiftProgram) none)))

/-- The potential row client computes the potential row. -/
theorem potRowClient_run (W i : ℕ) (vf : ℕ × Option (Fin 2)) :
    potRowClient.run ((W, i), vf) = potRowOf W i vf := by
  obtain ⟨v, _ | f⟩ := vf <;> simp [potRowClient, potRowOf, scatterProgram_run]

/-- The rows of one occurrence, costed. -/
def potOccClient : Program ((ℕ × ℕ) × (ℕ × (Oc × List ℕ))) (List BoolParityRow)
    (prodBitEncoding (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram))) RowsE_qBitShiftProgram := by
  let R := prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram
  let E := prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)
  let Wb := projectFirst R E
  let joi := projectSecond R E
  let j := (projectFirst N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let oi := (projectSecond N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let W := (projectFirst U_qBitShiftProgram N_qBitShiftProgram).comp Wb
  let i := Structured.add.comp (((projectSecond U_qBitShiftProgram N_qBitShiftProgram).comp Wb).fanout j)
  let zipped := (zipFramedListsWithDefault N_qBitShiftProgram (optionBitEncoding F2) none).comp
    (((projectSecond ob NL_qBitShiftProgram).comp oi).fanout (offP.comp ((projectFirst ob NL_qBitShiftProgram).comp oi)))
  exact (compactOptionFramedList Row_qBitShiftProgram ([], false)).comp ((retainedWordRow potRowClient).comp
    ((W.fanout i).fanout zipped))

/-- The potential occurrence client computes the rows of an occurrence. -/
theorem potOccClient_run (W b j : ℕ) (oi : Oc × List ℕ) :
    (potOccClient ob offP).run ((W, b), (j, oi)) = (oi.2.zip (offP.run oi.1)).filterMap (potRowOf W (b + j)) := by
  simp only [potOccClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Structured.add_run, zipFramedListsWithDefault_run, retainedWordRow_run, compactOptionFramedList_run,
    potRowClient_run]
  exact filterMap_zip_default _ (fun _ => rfl) _ _

/-- **The equations of the sector slots of printed bit data, costed.** -/
def slotRowsProgram : Program (QSkel Oc) (List BoolParityRow) (qSkelBits ob) RowsE_qBitShiftProgram := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)
  let w := projectFirst U_qBitShiftProgram OL
  let occs := projectSecond U_qBitShiftProgram OL
  let W := addUnary.comp (w.fanout ((framedListLengthUnary _).comp occs))
  exact (flattenFramedList Row_qBitShiftProgram).comp ((indexedRetainedWordRow (potOccClient ob offP)).comp
    ((W.fanout (unaryToBinary.comp w)).fanout occs))

/-- The slot rows program computes the slot rows. -/
theorem slotRowsProgram_run (sk : QSkel Oc) : (slotRowsProgram ob offP).run sk = slotRows offP.run sk := by
  simp only [slotRowsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, addUnary_run,
    framedListLengthUnary_run, unaryToBinary_run, indexedRetainedWordRow_run, flattenFramedList_run,
    potOccClient_run, slotRows]
  rfl

/-- The row of the fixed twist of one occurrence, costed. -/
def pinOccClient : Program ((ℕ × ℕ) × (ℕ × (Oc × List ℕ))) (Option BoolParityRow)
    (prodBitEncoding (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram))) (optionBitEncoding Row_qBitShiftProgram) := by
  let I := prodBitEncoding (prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram) (prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram))
  let R := prodBitEncoding U_qBitShiftProgram N_qBitShiftProgram
  let E := prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)
  let Wb := projectFirst R E
  let joi := projectSecond R E
  let j := (projectFirst N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let oi := (projectSecond N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let W := (projectFirst U_qBitShiftProgram N_qBitShiftProgram).comp Wb
  let i := Structured.add.comp (((projectSecond U_qBitShiftProgram N_qBitShiftProgram).comp Wb).fanout j)
  let of := pinP.comp ((projectFirst ob NL_qBitShiftProgram).comp oi)
  let row := (scatterProgram.comp ((W.fanout ((singletonFramedList N_qBitShiftProgram).comp i)).fanout (constant I Bits_qBitShiftProgram [true]))).fanout
    ((ofFiniteDomain F2 B_qBitShiftProgram fun f : Fin 2 => decide (f = 1)).comp ((optionGetD F2 0).comp of))
  exact (selectByBool (optionBitEncoding Row_qBitShiftProgram)).comp (((optionIsSome F2).comp of).fanout
    (((optionSome Row_qBitShiftProgram).comp row).fanout (constant I (optionBitEncoding Row_qBitShiftProgram) none)))

/-- The pin occurrence client computes the pin rows of an occurrence. -/
theorem pinOccClient_run (W b j : ℕ) (oi : Oc × List ℕ) :
    (pinOccClient ob pinP).run ((W, b), (j, oi)) =
      (pinP.run oi.1).map fun f => (scatter W [b + j] [true], decide (f = 1)) := by
  cases h : pinP.run oi.1 <;> simp [pinOccClient, h, scatterProgram_run]

/-- **The equations of the fixed twists of printed bit data, costed.** -/
def pinRowsP : Program (QSkel Oc) (List BoolParityRow) (qSkelBits ob) RowsE_qBitShiftProgram := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)
  let w := projectFirst U_qBitShiftProgram OL
  let occs := projectSecond U_qBitShiftProgram OL
  let W := addUnary.comp (w.fanout ((framedListLengthUnary _).comp occs))
  exact (compactOptionFramedList Row_qBitShiftProgram ([], false)).comp ((indexedRetainedWordRow (pinOccClient ob pinP)).comp
    ((W.fanout (unaryToBinary.comp w)).fanout occs))

/-- The pin rows program computes the pin rows. -/
theorem pinRowsP_run (sk : QSkel Oc) : (pinRowsP ob pinP).run sk = pinRows pinP.run sk := by
  simp only [pinRowsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, addUnary_run,
    framedListLengthUnary_run, unaryToBinary_run, indexedRetainedWordRow_run, compactOptionFramedList_run,
    pinOccClient_run, pinRows]

/-- **The equations of a potential of printed bit data, costed**: of the sector slots and of the fixed twists. -/
def potRowsProgram : Program (QSkel Oc) (List BoolParityRow) (qSkelBits ob) RowsE_qBitShiftProgram :=
  (appendFramedList Row_qBitShiftProgram).comp ((slotRowsProgram ob offP).fanout (pinRowsP ob pinP))

/-- The potential rows program computes the potential rows. -/
theorem potRowsProgram_run (sk : QSkel Oc) : (potRowsProgram ob offP pinP).run sk = potRows offP.run pinP.run sk := by
  simp only [potRowsProgram, Program.comp_run, Program.fanout_run, appendFramedList_run, slotRowsProgram_run, pinRowsP_run,
    potRows]

/-- The width of the equations of a potential, in unary. -/
def potWidthProgram : Program (QSkel Oc) ℕ (qSkelBits ob) U_qBitShiftProgram :=
  addUnary.comp ((projectFirst U_qBitShiftProgram (listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram))).fanout
    ((framedListLengthUnary _).comp (projectSecond U_qBitShiftProgram (listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)))))

/-- **The solver of the equations of a potential, costed.** -/
def potSolveRawProgram : Program (QSkel Oc) (Option (List Bool)) (qSkelBits ob) (optionBitEncoding Bits_qBitShiftProgram) :=
  qBitSolveProgram.comp ((potWidthProgram ob).fanout (potRowsProgram ob offP pinP))

/-- The raw potential solve program solves the potential rows. -/
theorem potSolveRawProgram_run (sk : QSkel Oc) :
    (potSolveRawProgram ob offP pinP).run sk = qBitSolveProgram.run (sk.1 + sk.2.length, potRows offP.run pinP.run sk) := by
  simp [potSolveRawProgram, potWidthProgram, potRowsProgram_run]

/-- The offsets of the occurrences from a solution: the values after the variables of the bit data. -/
def potOffsProgram : Program (QSkel Oc × List Bool) (List (Fin 2)) (prodBitEncoding (qSkelBits ob) Bits_qBitShiftProgram) CS := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)
  let w := unaryToBinary.comp ((projectFirst U_qBitShiftProgram OL).comp (projectFirst (qSkelBits ob) Bits_qBitShiftProgram))
  exact (mapFramedList (ofFiniteDomain B_qBitShiftProgram F2 fun b : Bool => if b then (1 : Fin 2) else 0)).comp
    ((dropVariableFramedList B_qBitShiftProgram).comp (w.fanout (projectSecond (qSkelBits ob) Bits_qBitShiftProgram)))

/-- The offsets program reads the offsets from the solution. -/
theorem potOffsProgram_run (sk : QSkel Oc) (vals : List Bool) :
    (potOffsProgram ob).run (sk, vals) = (vals.drop sk.1).map fun b => if b then 1 else 0 := by
  simp [potOffsProgram, ofFiniteDomain_run']

/-! ## The bit data with offsets and the adjustment -/

/-- The occurrence of printed bit data with its offset, costed. -/
def skelShiftClient : Program (List (Fin 2) × (ℕ × (Oc × List ℕ))) ((Oc × Fin 2) × List ℕ)
    (prodBitEncoding CS (prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram))) (prodBitEncoding (prodBitEncoding ob F2) NL_qBitShiftProgram) := by
  let E := prodBitEncoding N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)
  let cs := projectFirst CS E
  let joi := projectSecond CS E
  let j := (projectFirst N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let oi := (projectSecond N_qBitShiftProgram (prodBitEncoding ob NL_qBitShiftProgram)).comp joi
  let f := (selectFramedListGetD F2 0).comp (j.fanout cs)
  exact (((projectFirst ob NL_qBitShiftProgram).comp oi).fanout f).fanout ((projectSecond ob NL_qBitShiftProgram).comp oi)

/-- **Printed bit data with offsets, costed.** -/
def skelShiftProgram : Program (List (Fin 2) × QSkel Oc) (QSkel (Oc × Fin 2)) (prodBitEncoding CS (qSkelBits ob))
    (qSkelBits (prodBitEncoding ob F2)) := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)
  let cs := projectFirst CS (qSkelBits ob)
  let sk := projectSecond CS (qSkelBits ob)
  exact ((projectFirst U_qBitShiftProgram OL).comp sk).fanout ((indexedRetainedWordRow (skelShiftClient ob)).comp
    (cs.fanout ((projectSecond U_qBitShiftProgram OL).comp sk)))

/-- The skeleton shift program shifts the skeleton. -/
theorem skelShiftProgram_run (cs : List (Fin 2)) (sk : QSkel Oc) : (skelShiftProgram ob).run (cs, sk) = skelShift cs sk := by
  simp [skelShiftProgram, skelShiftClient, skelShift, List.getD_eq_getElem?_getD]

/-- **The codes negated at the offset occurrences, costed.** -/
def shiftCodesProgram : Program (List (Fin 2) × List (Fin 4)) (List (Fin 4)) (prodBitEncoding CS (listBitEncoding F4_qBitShiftProgram))
    (listBitEncoding F4_qBitShiftProgram) := by
  let client : Program (List (Fin 2) × (ℕ × Fin 4)) (Fin 4) (prodBitEncoding CS (prodBitEncoding N_qBitShiftProgram F4_qBitShiftProgram)) F4_qBitShiftProgram :=
    (ofFiniteDomain (prodBitEncoding F2 F4_qBitShiftProgram) F4_qBitShiftProgram fun p : Fin 2 × Fin 4 => shiftF p.1 p.2).comp
      (((selectFramedListGetD F2 0).comp (((projectFirst N_qBitShiftProgram F4_qBitShiftProgram).comp (projectSecond CS _)).fanout
        (projectFirst CS _))).fanout ((projectSecond N_qBitShiftProgram F4_qBitShiftProgram).comp (projectSecond CS _)))
  exact indexedRetainedWordRow client

/-- The code shift program shifts the codes. -/
theorem shiftCodesProgram_run (cs : List (Fin 2)) (codes : List (Fin 4)) :
    shiftCodesProgram.run (cs, codes) = shiftCodes cs codes := by
  simp [shiftCodesProgram, shiftCodes, List.getD_eq_getElem?_getD]

/-- The value of `toFin4 n` is `n` modulo `4`. -/
theorem toFin4_val (n : ℕ) : (((toFin4.run n).val : ℕ) : ZMod 4) = (n : ZMod 4) := by
  rw [toFin4_run]
  exact ZMod.natCast_zmod_val (n := 4) _

/-- **The exponent of the fixed root at offsets, costed.** -/
def shiftPhaseExpProgram : Program (List (Fin 2) × List (Fin 4)) (Fin 4) (prodBitEncoding CS (listBitEncoding F4_qBitShiftProgram)) F4_qBitShiftProgram := by
  let client : Program (List (Fin 2) × (ℕ × Fin 4)) ℕ (prodBitEncoding CS (prodBitEncoding N_qBitShiftProgram F4_qBitShiftProgram)) N_qBitShiftProgram :=
    (ofFiniteDomain (prodBitEncoding F2 F4_qBitShiftProgram) N_qBitShiftProgram fun p : Fin 2 × Fin 4 => p.1.val * p.2.val).comp
      (((selectFramedListGetD F2 0).comp (((projectFirst N_qBitShiftProgram F4_qBitShiftProgram).comp (projectSecond CS _)).fanout
        (projectFirst CS _))).fanout ((projectSecond N_qBitShiftProgram F4_qBitShiftProgram).comp (projectSecond CS _)))
  exact toFin4.comp (naturalListSum.comp (indexedRetainedWordRow client))

/-- The phase exponent shift program computes `shiftPhaseExp cs codes`, read in `ZMod 4`. -/
theorem shiftPhaseExpProgram_run (cs : List (Fin 2)) (codes : List (Fin 4)) :
    (((shiftPhaseExpProgram.run (cs, codes)).val : ℕ) : ZMod 4) = shiftPhaseExp cs codes := by
  simp only [shiftPhaseExpProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    indexedRetainedWordRow_run, selectFramedListGetD_run, ofFiniteDomain_run, naturalListSum_run, toFin4_val,
    shiftPhaseExp]
  rw [Nat.cast_list_sum, map_mapIdx']
  simp [Nat.cast_mul, List.getD_eq_getElem?_getD]

/-! ## The bit program with offsets -/

variable (L : ExactFieldPresentation) (ι : L.K)

/-- **The bit program with the offsets of the paths, costed** (Lemma 17.27, Clifford summands): solve the equations of a
potential of the offsets; without a solution return zero; otherwise print the bit system of the bit data with offsets
at the local tables of the offset codes, run the bit program, multiply its phase by the fixed root of the codes of the
offset occurrences and negate those codes. -/
def qBitShiftP : Program (Ctx × QSkel Oc) (L.K × List (Fin 4)) (prodBitEncoding cb (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits) := by
  let P := L.toValueCodecPresentation
  let I := prodBitEncoding cb (qSkelBits ob)
  let O := prodBitEncoding P.bitEncoding qCodesBits
  let c := projectFirst cb (qSkelBits ob)
  let sk := projectSecond cb (qSkelBits ob)
  let raw := (potSolveRawProgram ob offP pinP).comp sk
  let present := (optionIsSome Bits_qBitShiftProgram).comp raw
  let cs := (potOffsProgram ob).comp (sk.fanout ((optionGetD Bits_qBitShiftProgram []).comp raw))
  let sk' := (skelShiftProgram ob).comp (cs.fanout sk)
  let res := (qBitOfSystem P ι).comp ((qSysProgram cb (prodBitEncoding ob F2) tbl2P).comp (c.fanout sk'))
  let codes := (projectSecond P.bitEncoding qCodesBits).comp res
  let root := (ofFiniteDomain F4_qBitShiftProgram P.bitEncoding fun t : Fin 4 => fourthPhase ι (((t.val : ℕ) : ZMod 4))).comp
    (shiftPhaseExpProgram.comp (cs.fanout codes))
  let val := P.multiplicationProgram.comp (((projectFirst P.bitEncoding qCodesBits).comp res).fanout root)
  let out := val.fanout (shiftCodesProgram.comp (cs.fanout codes))
  exact (selectByBool O).comp (present.fanout (out.fanout (constant I O (0, []))))

set_option backward.isDefEq.respectTransparency false in
/-- **The bit program with offsets computes the bit computation with offsets** at the local tables of the offset codes
of the context. -/
theorem qBitShiftProgram_run (c : Ctx) (sk : QSkel Oc) :
    (qBitShiftP cb ob tbl2P offP pinP L ι).run (c, sk) =
      qBitShiftRun L ι offP.run pinP.run (fun os => tbl2P.run (c, os)) sk := by
  unfold qBitShiftRun potSolve
  cases h : qBitSolveProgram.run (sk.1 + sk.2.length, potRows offP.run pinP.run sk) with
  | none =>
    simp [qBitShiftP, potSolveRawProgram_run, h]
  | some vals =>
    simp only [qBitShiftP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      potSolveRawProgram_run, h, optionIsSome_run, optionGetD_run, potOffsProgram_run, skelShiftProgram_run, qSysProgram_run,
      shiftCodesProgram_run, ofFiniteDomain_run, shiftPhaseExpProgram_run, selectByBool_run, Option.map_some, Option.isSome_some,
      Option.getD_some, ↓reduceIte, SymPlGH.Statement.Presentation.multiplicationProgram_run]

/-! ## Offsets and fixed twists read at a context -/

section Ctx

variable {Oc Oc' : Type}

/-- **Printed bit data with its codes renamed.** -/
def mapSkel (g : Oc → Oc') (sk : QSkel Oc) : QSkel Oc' := (sk.1, sk.2.map fun oi => (g oi.1, oi.2))

/-- An index map after a map. -/
theorem mapIdx_map_pair {α β γ : Type} (l : List α) (f : α → β) (g : ℕ → β → γ) :
    (l.map f).mapIdx g = l.mapIdx fun i a => g i (f a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_mapIdx]

/-- The potential rows after mapping the skeleton. -/
theorem potRows_mapSkel (offF : Oc' → List (Option (Fin 2))) (pinF : Oc' → Option (Fin 2)) (g : Oc → Oc')
    (sk : QSkel Oc) : potRows offF pinF (mapSkel g sk) = potRows (fun o => offF (g o)) (fun o => pinF (g o)) sk := by
  simp only [potRows, slotRows, pinRows, mapSkel, List.length_map, mapIdx_map_pair]

/-- The potential solution after mapping the skeleton. -/
theorem potSolve_mapSkel (offF : Oc' → List (Option (Fin 2))) (pinF : Oc' → Option (Fin 2)) (g : Oc → Oc')
    (sk : QSkel Oc) : potSolve offF pinF (mapSkel g sk) = potSolve (fun o => offF (g o)) (fun o => pinF (g o)) sk := by
  unfold potSolve
  rw [potRows_mapSkel]
  simp only [mapSkel, List.length_map]

/-- Shifting commutes with mapping the skeleton. -/
theorem skelShift_mapSkel (g : Oc → Oc') (cs : List (Fin 2)) (sk : QSkel Oc) :
    skelShift cs (mapSkel g sk) = mapSkel (fun os => (g os.1, os.2)) (skelShift cs sk) := by
  simp only [skelShift, mapSkel, mapIdx_map_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_mapIdx]

/-- The bit system after mapping the skeleton. -/
theorem qSysOf_mapSkel (tab : Oc' → QLocal) (g : Oc → Oc') (sk : QSkel Oc) :
    qSysOf tab (mapSkel g sk) = qSysOf (fun o => tab (g o)) sk := by
  simp [qSysOf, skelTerms, mapSkel, List.flatMap_map, List.map_map, Function.comp_def]

/-- **The bit computation with offsets is natural in the codes.** -/
theorem qBitShiftRun_mapSkel (L : ExactFieldPresentation) (ι : L.K) (offF : Oc' → List (Option (Fin 2)))
    (pinF : Oc' → Option (Fin 2)) (tab2 : Oc' × Fin 2 → QLocal) (g : Oc → Oc') (sk : QSkel Oc) :
    qBitShiftRun L ι offF pinF tab2 (mapSkel g sk) =
      qBitShiftRun L ι (fun o => offF (g o)) (fun o => pinF (g o)) (fun os => tab2 (g os.1, os.2)) sk := by
  unfold qBitShiftRun
  rw [potSolve_mapSkel]
  cases potSolve (fun o => offF (g o)) (fun o => pinF (g o)) sk with
  | none => rfl
  | some cs => simp only [skelShift_mapSkel, qSysOf_mapSkel]

variable {Ctx : Type} (cb : BitEncoding Ctx) (ob : BitEncoding Oc)

/-- The code of one occurrence paired with the context, costed. -/
def ctxOccClient : Program (Ctx × (Oc × List ℕ)) ((Ctx × Oc) × List ℕ) (prodBitEncoding cb (prodBitEncoding ob NL_qBitShiftProgram))
    (prodBitEncoding (prodBitEncoding cb ob) NL_qBitShiftProgram) := by
  let E := prodBitEncoding ob NL_qBitShiftProgram
  let c := projectFirst cb E
  let oi := projectSecond cb E
  exact (c.fanout ((projectFirst ob NL_qBitShiftProgram).comp oi)).fanout ((projectSecond ob NL_qBitShiftProgram).comp oi)

/-- **Printed bit data with every code paired with the context, costed.** -/
def ctxSkelProgram : Program (Ctx × QSkel Oc) (QSkel (Ctx × Oc)) (prodBitEncoding cb (qSkelBits ob))
    (qSkelBits (prodBitEncoding cb ob)) := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qBitShiftProgram)
  let c := projectFirst cb (qSkelBits ob)
  let sk := projectSecond cb (qSkelBits ob)
  exact ((projectFirst U_qBitShiftProgram OL).comp sk).fanout ((retainedWordRow (ctxOccClient cb ob)).comp
    (c.fanout ((projectSecond U_qBitShiftProgram OL).comp sk)))

/-- The context skeleton program pairs the skeleton with the context. -/
theorem ctxSkelProgram_run (c : Ctx) (sk : QSkel Oc) : (ctxSkelProgram cb ob).run (c, sk) = mapSkel (Prod.mk c) sk := by
  simp [ctxSkelProgram, ctxOccClient, mapSkel, retainedWordRow_run]

/-- The tables of the paired codes at the context of the pair, costed. -/
def tbl2CtxProgram (tbl2P : Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2)) qLocalBits) :
    Program (Ctx × ((Ctx × Oc) × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding (prodBitEncoding cb ob) F2))
      qLocalBits := by
  let E := prodBitEncoding (prodBitEncoding cb ob) F2
  let cof := projectSecond cb E
  let co := (projectFirst (prodBitEncoding cb ob) F2).comp cof
  let f := (projectSecond (prodBitEncoding cb ob) F2).comp cof
  exact tbl2P.comp (((projectFirst cb ob).comp co).fanout (((projectSecond cb ob).comp co).fanout f))

/-- The two-table program with context. -/
theorem tbl2CtxProgram_run (tbl2P : Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2))
    qLocalBits) (c c' : Ctx) (o : Oc) (f : Fin 2) :
    (tbl2CtxProgram cb ob tbl2P).run (c, ((c', o), f)) = tbl2P.run (c', (o, f)) := by
  simp [tbl2CtxProgram]

variable (tbl2P : Program (Ctx × (Oc × Fin 2)) QLocal (prodBitEncoding cb (prodBitEncoding ob F2)) qLocalBits)
  (offP : Program (Ctx × Oc) (List (Option (Fin 2))) (prodBitEncoding cb ob) qOffBits)
  (pinP : Program (Ctx × Oc) (Option (Fin 2)) (prodBitEncoding cb ob) (optionBitEncoding (finBitEncoding 2)))
  (L : ExactFieldPresentation) (ι : L.K)

/-- **The bit program with the offsets and fixed twists read at the context, costed** (Lemma 17.27, Clifford
summands): the bit program with offsets on the printed bit data with every code paired with the context. -/
def qBitShiftCtxP : Program (Ctx × QSkel Oc) (L.K × List (Fin 4)) (prodBitEncoding cb (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits) :=
  (qBitShiftP cb (prodBitEncoding cb ob) (tbl2CtxProgram cb ob tbl2P) offP pinP L ι).comp
    ((projectFirst cb (qSkelBits ob)).fanout (ctxSkelProgram cb ob))

/-- **The bit program with offsets read at the context computes the bit computation with these offsets.** -/
theorem qBitShiftCtxProgram_run (c : Ctx) (sk : QSkel Oc) :
    (qBitShiftCtxP cb ob tbl2P offP pinP L ι).run (c, sk) =
      qBitShiftRun L ι (fun o => offP.run (c, o)) (fun o => pinP.run (c, o)) (fun os => tbl2P.run (c, os)) sk := by
  simp only [qBitShiftCtxP, Program.comp_run, Program.fanout_run, projectFirst_run, ctxSkelProgram_run]
  rw [qBitShiftProgram_run, qBitShiftRun_mapSkel]
  simp only [tbl2CtxProgram_run]

end Ctx

end SymPlGH.Evaluation.Ordinary.TypedRecord
