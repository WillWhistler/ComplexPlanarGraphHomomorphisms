module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# The program printing the bit system

Lemma 17.27, Clifford summands (one affine binary sum with quadratic phase per complete entry; the
cost is polynomial). From a context (the label and the tuples) and printed bit data, `qSysProgram` prints the bit system
`qSysOf` at the local tables returned by a table program (`qSysProgram_run`). A printed row has at each variable the
parity of the number of listed coefficients there (`scatter_eq_range`, `scatBit_eq_count`); the polar form and the phase
of the printed terms at unit vectors are counted term by term (`termsMatrix_eq`, `termsPhases_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

/-! ## Counting -/

/-- Whether an optional variable is the variable `i`. -/
def eqo (o : Option ℕ) (i : ℕ) : Bool := decide (o = some i)

/-- The contribution of a term to the polar form at the unit vectors `i`, `j`. -/
def polarNat (i j : ℕ) (t : QTerm) : ℕ :=
  if t.1 then (if t.2.2.1 = some i ∧ t.2.2.2 = some j then 1 else 0) +
    (if t.2.2.1 = some j ∧ t.2.2.2 = some i then 1 else 0)
  else if t.2.1.val % 2 = 1 ∧ t.2.2.1 = some i ∧ t.2.2.1 = some j then 1 else 0

/-- The contribution of a term to the phase at the unit vector `i`. -/
def valNat (i : ℕ) (t : QTerm) : ℕ :=
  if t.1 then (if t.2.2.1 = some i ∧ t.2.2.2 = some i then 2 else 0) else if t.2.2.1 = some i then t.2.1.val else 0

variable {w : ℕ}

private theorem cast_val_two (a : Fin 4) : (((a.val : ℕ) : ZMod 2)) = if a.val % 2 = 1 then 1 else 0 := by
  revert a
  decide

/-- The polar form of a term at two basis assignments. -/
theorem termPolar_single (i j : Fin w) (t : QTerm) :
    termPolar (Pi.single i (1 : ZMod 2)) (Pi.single j 1) t = (polarNat i j t : ZMod 2) := by
  obtain ⟨b, a, o, o'⟩ := t
  cases b
  · simp only [termPolar, polarNat, varVal_single, cast_val_two, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · simp only [termPolar, polarNat, varVal_single, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)

/-- The value of a term at a basis assignment. -/
theorem termVal_single (i : Fin w) (t : QTerm) :
    termVal (Pi.single i (1 : ZMod 2)) t = (valNat i t : ZMod 4) := by
  obtain ⟨b, a, o, o'⟩ := t
  have h1' : z4OfF2 (1 : ZMod 2) = 1 := rfl
  cases b
  · simp only [termVal, valNat, varVal_single, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [h1']
  · simp only [termVal, valNat, varVal_single, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)

private theorem natCast_two_eq_one (n : ℕ) : ((n : ZMod 2) = 1) ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- The entries of the terms matrix. -/
theorem termsMatrix_eq (ts : List QTerm) (i j : Fin w) :
    termsMatrix w ts i j = decide ((ts.map (polarNat i j)).sum % 2 = 1) := by
  rw [termsMatrix, termsPolar_apply]
  have : (ts.map (termPolar (Pi.single i (1 : ZMod 2)) (Pi.single j 1))) =
      ts.map fun t => ((polarNat i j t : ℕ) : ZMod 2) := List.map_congr_left fun t _ => termPolar_single i j t
  have e : (ts.map fun t => ((polarNat i j t : ℕ) : ZMod 2)).sum = (((ts.map (polarNat i j)).sum : ℕ) : ZMod 2) := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [this, e]
  exact decide_eq_decide.2 (natCast_two_eq_one _)

/-- The entries of the terms phases. -/
theorem termsPhases_eq (ts : List QTerm) (i : Fin w) :
    termsPhases w ts i = (((ts.map (valNat i)).sum : ℕ) : ZMod 4) := by
  show termsQuad ts (Pi.single i (1 : ZMod 2)) = _
  rw [termsQuad_apply]
  have : (ts.map (termVal (Pi.single i (1 : ZMod 2)))) = ts.map fun t => ((valNat i t : ℕ) : ZMod 4) :=
    List.map_congr_left fun t _ => termVal_single i t
  rw [this, Nat.cast_list_sum, List.map_map]
  rfl

/-- A scattered bit is the parity of the matching indices. -/
theorem scatBit_eq_count : ∀ (ids : List ℕ) (cs : List Bool) (g : ℕ),
    scatBit ids cs g =
      decide (((ids.mapIdx fun k i => (i, cs[k]?.getD false)).countP fun p => p.2 && decide (p.1 = g)) % 2 = 1)
  | [], _, _ => rfl
  | i :: is, [], g => by
    have : ∀ l : List ℕ, (l.mapIdx fun k i => (i, ([] : List Bool)[k]?.getD false)).countP
        (fun p => p.2 && decide (p.1 = g)) = 0 := by
      intro l
      rw [List.countP_eq_zero]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hp
      simp
    rw [this]
    rfl
  | i :: is, c :: cs, g => by
    rw [scatBit, scatBit_eq_count is cs g, List.mapIdx_cons, List.countP_cons]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    have key : ∀ n : ℕ, (xor (c && decide (i = g)) (decide (n % 2 = 1))) =
        decide ((n + if (c && decide (i = g)) = true then 1 else 0) % 2 = 1) := by
      intro n
      rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> cases c <;> by_cases h : i = g <;> simp [h, h'] <;> omega
    exact key _

/-- A scattered row as a map over the range. -/
theorem scatter_eq_range (ids : List ℕ) (cs : List Bool) :
    scatter w ids cs = (List.range w).map (scatBit ids cs) := by
  apply List.ext_getElem
  · simp [scatter]
  · intro j h₁ h₂
    simp [scatter]

/-! ## Programs -/

abbrev N_qSysProgram := natBitEncoding
abbrev U_qSysProgram := unaryNatBitEncoding
abbrev B_qSysProgram := boolBitEncoding
abbrev Bits_qSysProgram := listBitEncoding boolBitEncoding
abbrev NL_qSysProgram := listBitEncoding natBitEncoding
abbrev QSysProgram.F4 := finBitEncoding 4
open QSysProgram
abbrev ON_qSysProgram := optionBitEncoding natBitEncoding

/-- Bits of a term. -/
abbrev qTermBits : BitEncoding QTerm := prodBitEncoding B_qSysProgram (prodBitEncoding F4 (prodBitEncoding ON_qSysProgram ON_qSysProgram))

/-- Bits of a local table. -/
abbrev qLocalBits : BitEncoding QLocal :=
  prodBitEncoding (listBitEncoding (prodBitEncoding Bits_qSysProgram B_qSysProgram)) (prodBitEncoding Bits_qSysProgram (prodBitEncoding F4
    (prodBitEncoding (listBitEncoding F4) (prodBitEncoding (listBitEncoding (prodBitEncoding N_qSysProgram N_qSysProgram)) F4))))

/-- Bits of printed bit data. -/
abbrev qSkelBits {Oc : Type} (ob : BitEncoding Oc) : BitEncoding (QSkel Oc) :=
  prodBitEncoding U_qSysProgram (listBitEncoding (prodBitEncoding ob NL_qSysProgram))

/-- The entry of a list at an index, if any. -/
def getOptProgram : Program (ℕ × List ℕ) (Option ℕ) (prodBitEncoding N_qSysProgram NL_qSysProgram) ON_qSysProgram := by
  let k := projectFirst N_qSysProgram NL_qSysProgram
  let ids := projectSecond N_qSysProgram NL_qSysProgram
  let inRange := lessThan.comp (k.fanout ((lengthFramedList N_qSysProgram).comp ids))
  let val := (optionSome N_qSysProgram).comp ((selectFramedListGetD N_qSysProgram 0).comp (k.fanout ids))
  exact (selectByBool ON_qSysProgram).comp (inRange.fanout (val.fanout (constant _ ON_qSysProgram none)))

/-- The lookup program returns the `k`th entry, if any. -/
theorem getOptProgram_run (k : ℕ) (ids : List ℕ) : getOptProgram.run (k, ids) = ids[k]? := by
  by_cases h : k < ids.length
  · simp only [getOptProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      lengthFramedList_run, lessThan_run, selectFramedListGetD_run, optionSome_run, constant_run, selectByBool_run,
      h, decide_true, ↓reduceIte, List.getElem?_eq_getElem h, Option.getD_some]
  · simp [getOptProgram, h]

/-- Whether an optional variable is a given variable. -/
def eqoProgram : Program (Option ℕ × ℕ) Bool (prodBitEncoding ON_qSysProgram N_qSysProgram) B_qSysProgram := by
  let o := projectFirst ON_qSysProgram N_qSysProgram
  let i := projectSecond ON_qSysProgram N_qSysProgram
  let isSome := (optionIsSome N_qSysProgram).comp o
  let eq := equal.comp (((optionGetD N_qSysProgram 0).comp o).fanout i)
  exact (ofFiniteDomain (prodBitEncoding B_qSysProgram B_qSysProgram) B_qSysProgram fun p : Bool × Bool => p.1 && p.2).comp (isSome.fanout eq)

/-- The option equality program tests `o = some i`. -/
theorem eqoProgram_run (o : Option ℕ) (i : ℕ) : eqoProgram.run (o, i) = eqo o i := by
  cases o <;> simp [eqoProgram, eqo]

/-- The coefficient of a printed row at a variable. -/
def scatBitProgram : Program ((List ℕ × List Bool) × ℕ) Bool (prodBitEncoding (prodBitEncoding NL_qSysProgram Bits_qSysProgram) N_qSysProgram) B_qSysProgram := by
  let lists := projectFirst (prodBitEncoding NL_qSysProgram Bits_qSysProgram) N_qSysProgram
  let g := projectSecond (prodBitEncoding NL_qSysProgram Bits_qSysProgram) N_qSysProgram
  let zipped := (zipFramedListsWithDefault N_qSysProgram B_qSysProgram false).comp lists
  let client : Program (ℕ × (ℕ × Bool)) Bool (prodBitEncoding N_qSysProgram (prodBitEncoding N_qSysProgram B_qSysProgram)) B_qSysProgram :=
    (ofFiniteDomain (prodBitEncoding B_qSysProgram B_qSysProgram) B_qSysProgram fun p : Bool × Bool => p.1 && p.2).comp
      (((projectSecond N_qSysProgram B_qSysProgram).comp (projectSecond N_qSysProgram (prodBitEncoding N_qSysProgram B_qSysProgram))).fanout
        (equal.comp (((projectFirst N_qSysProgram B_qSysProgram).comp (projectSecond N_qSysProgram (prodBitEncoding N_qSysProgram B_qSysProgram))).fanout
          (projectFirst N_qSysProgram (prodBitEncoding N_qSysProgram B_qSysProgram)))))
  let marks := (retainedWordRow client).comp (g.fanout zipped)
  exact parity.comp ((lengthFramedList B_qSysProgram).comp ((filterFramedList (Program.identity B_qSysProgram)).comp marks))

/-- The scattered bit program computes a scattered bit. -/
theorem scatBitProgram_run (ids : List ℕ) (cs : List Bool) (g : ℕ) :
    scatBitProgram.run ((ids, cs), g) = scatBit ids cs g := by
  rw [scatBit_eq_count]
  simp only [scatBitProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    zipFramedListsWithDefault_run, retainedWordRow_run, filterFramedList_run,
    lengthFramedList_run, parity_run, ofFiniteDomain_run, equal_run]
  congr 2
  rw [List.countP_eq_length_filter, List.filter_map, List.length_map]
  rfl

/-- **A printed row**: the coefficients `cs` at the variables `ids`, on `w` variables. -/
def scatterProgram : Program ((ℕ × List ℕ) × List Bool) (List Bool) (prodBitEncoding (prodBitEncoding U_qSysProgram NL_qSysProgram) Bits_qSysProgram)
    Bits_qSysProgram := by
  let I := prodBitEncoding (prodBitEncoding U_qSysProgram NL_qSysProgram) Bits_qSysProgram
  let w := (projectFirst U_qSysProgram NL_qSysProgram).comp (projectFirst (prodBitEncoding U_qSysProgram NL_qSysProgram) Bits_qSysProgram)
  let ids := (projectSecond U_qSysProgram NL_qSysProgram).comp (projectFirst (prodBitEncoding U_qSysProgram NL_qSysProgram) Bits_qSysProgram)
  let cs := projectSecond (prodBitEncoding U_qSysProgram NL_qSysProgram) Bits_qSysProgram
  exact (retainedWordRow scatBitProgram).comp ((ids.fanout cs).fanout (unaryRange.comp w))

/-- The scatter program scatters the coefficients to their indices. -/
theorem scatterProgram_run (w : ℕ) (ids : List ℕ) (cs : List Bool) :
    scatterProgram.run ((w, ids), cs) = scatter w ids cs := by
  rw [scatter_eq_range]
  simp [scatterProgram, scatBitProgram_run]

abbrev QSysProgram.RowsE := listBitEncoding (prodBitEncoding Bits_qSysProgram B_qSysProgram)
abbrev QSysProgram.Q5 := prodBitEncoding (listBitEncoding (prodBitEncoding N_qSysProgram N_qSysProgram)) F4
abbrev QSysProgram.Q4 := prodBitEncoding (listBitEncoding F4) Q5
abbrev QSysProgram.Q3 := prodBitEncoding F4 Q4
abbrev QSysProgram.Q2 := prodBitEncoding Bits_qSysProgram Q3

/-- Mapping after an index map is an index map. -/
theorem map_mapIdx' {α β γ : Type} (g : β → γ) : ∀ (f : ℕ → α → β) (l : List α),
    (l.mapIdx f).map g = l.mapIdx fun i a => g (f i a)
  | _, [] => rfl
  | f, a :: l => by simp only [List.mapIdx_cons, List.map_cons, map_mapIdx' g _ l]

/-- **The terms of the local phase of an occurrence**, from its local table and its port variables. -/
def localTermsProgram : Program (QLocal × List ℕ) (List QTerm) (prodBitEncoding qLocalBits NL_qSysProgram)
    (listBitEncoding qTermBits) := by
  let I := prodBitEncoding qLocalBits NL_qSysProgram
  let t := projectFirst qLocalBits NL_qSysProgram
  let ids := projectSecond qLocalBits NL_qSysProgram
  let q2 := (projectSecond RowsE Q2).comp t
  let q3 := (projectSecond Bits_qSysProgram Q3).comp q2
  let q4 := (projectSecond F4 Q4).comp q3
  let c := (projectFirst F4 Q4).comp q3
  let lin := (projectFirst (listBitEncoding F4) Q5).comp q4
  let quad := (projectFirst (listBitEncoding (prodBitEncoding N_qSysProgram N_qSysProgram)) F4).comp
    ((projectSecond (listBitEncoding F4) Q5).comp q4)
  let constT : Program _ QTerm I qTermBits :=
    (constant I B_qSysProgram false).fanout (c.fanout ((constant I ON_qSysProgram (some 0)).fanout (constant I ON_qSysProgram none)))
  let linClient : Program (List ℕ × (ℕ × Fin 4)) QTerm (prodBitEncoding NL_qSysProgram (prodBitEncoding N_qSysProgram F4)) qTermBits :=
    (constant _ B_qSysProgram false).fanout (((projectSecond N_qSysProgram F4).comp (projectSecond NL_qSysProgram (prodBitEncoding N_qSysProgram F4))).fanout
      ((getOptProgram.comp (((projectFirst N_qSysProgram F4).comp (projectSecond NL_qSysProgram (prodBitEncoding N_qSysProgram F4))).fanout
        (projectFirst NL_qSysProgram (prodBitEncoding N_qSysProgram F4)))).fanout (constant _ ON_qSysProgram none)))
  let quadClient : Program (List ℕ × (ℕ × ℕ)) QTerm (prodBitEncoding NL_qSysProgram (prodBitEncoding N_qSysProgram N_qSysProgram)) qTermBits :=
    (constant _ B_qSysProgram true).fanout ((constant _ F4 0).fanout
      ((getOptProgram.comp (((projectFirst N_qSysProgram N_qSysProgram).comp (projectSecond NL_qSysProgram (prodBitEncoding N_qSysProgram N_qSysProgram))).fanout
        (projectFirst NL_qSysProgram (prodBitEncoding N_qSysProgram N_qSysProgram)))).fanout
        (getOptProgram.comp (((projectSecond N_qSysProgram N_qSysProgram).comp (projectSecond NL_qSysProgram (prodBitEncoding N_qSysProgram N_qSysProgram))).fanout
          (projectFirst NL_qSysProgram (prodBitEncoding N_qSysProgram N_qSysProgram))))))
  let linT := (retainedWordRow linClient).comp (ids.fanout ((enumerateFramedList F4).comp lin))
  let quadT := (retainedWordRow quadClient).comp (ids.fanout quad)
  exact (consFramedList qTermBits).comp (constT.fanout ((appendFramedList qTermBits).comp (linT.fanout quadT)))

/-- The local terms program computes the terms of a local table. -/
theorem localTermsProgram_run (t : QLocal) (ids : List ℕ) :
    localTermsProgram.run (t, ids) = localTerms t ids := by
  simp only [localTermsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, retainedWordRow_run, enumerateFramedList_run, appendFramedList_run, consFramedList_run,
    getOptProgram_run, map_mapIdx', localTerms]

variable {Ctx Oc : Type} (cb : BitEncoding Ctx) (ob : BitEncoding Oc)
  (tblP : Program (Ctx × Oc) QLocal (prodBitEncoding cb ob) qLocalBits)

/-- **The terms of the phase of printed bit data** at the local tables of a context. -/
def termsProgram : Program (Ctx × List (Oc × List ℕ)) (List QTerm)
    (prodBitEncoding cb (listBitEncoding (prodBitEncoding ob NL_qSysProgram))) (listBitEncoding qTermBits) := by
  let client : Program (Ctx × (Oc × List ℕ)) (List QTerm) (prodBitEncoding cb (prodBitEncoding ob NL_qSysProgram))
      (listBitEncoding qTermBits) :=
    localTermsProgram.comp ((tblP.comp ((projectFirst cb (prodBitEncoding ob NL_qSysProgram)).fanout
      ((projectFirst ob NL_qSysProgram).comp (projectSecond cb (prodBitEncoding ob NL_qSysProgram))))).fanout
      ((projectSecond ob NL_qSysProgram).comp (projectSecond cb (prodBitEncoding ob NL_qSysProgram))))
  exact (flattenFramedList qTermBits).comp (retainedWordRow client)

/-- The terms program computes the terms of the occurrences. -/
theorem termsProgram_run (c : Ctx) (occs : List (Oc × List ℕ)) :
    (termsProgram cb ob tblP).run (c, occs) = skelTerms (fun o => tblP.run (c, o)) occs := by
  simp only [termsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    retainedWordRow_run, flattenFramedList_run, localTermsProgram_run, skelTerms, List.flatMap_def]

/-- The contribution of a term to the polar form at two unit vectors. -/
def polarClient : Program ((ℕ × ℕ) × QTerm) ℕ (prodBitEncoding (prodBitEncoding N_qSysProgram N_qSysProgram) qTermBits) N_qSysProgram := by
  let ij := projectFirst (prodBitEncoding N_qSysProgram N_qSysProgram) qTermBits
  let t := projectSecond (prodBitEncoding N_qSysProgram N_qSysProgram) qTermBits
  let i := (projectFirst N_qSysProgram N_qSysProgram).comp ij
  let j := (projectSecond N_qSysProgram N_qSysProgram).comp ij
  let b := (projectFirst B_qSysProgram _).comp t
  let a := (projectFirst F4 _).comp ((projectSecond B_qSysProgram _).comp t)
  let o := (projectFirst ON_qSysProgram ON_qSysProgram).comp ((projectSecond F4 _).comp ((projectSecond B_qSysProgram _).comp t))
  let o' := (projectSecond ON_qSysProgram ON_qSysProgram).comp ((projectSecond F4 _).comp ((projectSecond B_qSysProgram _).comp t))
  let e1 := eqoProgram.comp (o.fanout i)
  let e2 := eqoProgram.comp (o'.fanout j)
  let e3 := eqoProgram.comp (o.fanout j)
  let e4 := eqoProgram.comp (o'.fanout i)
  exact (ofFiniteDomain (prodBitEncoding B_qSysProgram (prodBitEncoding F4 (prodBitEncoding B_qSysProgram (prodBitEncoding B_qSysProgram
    (prodBitEncoding B_qSysProgram B_qSysProgram))))) N_qSysProgram fun p : Bool × Fin 4 × Bool × Bool × Bool × Bool =>
      if p.1 then (if p.2.2.1 && p.2.2.2.1 then 1 else 0) + (if p.2.2.2.2.1 && p.2.2.2.2.2 then 1 else 0)
      else if decide (p.2.1.val % 2 = 1) && p.2.2.1 && p.2.2.2.2.1 then 1 else 0).comp
    (b.fanout (a.fanout (e1.fanout (e2.fanout (e3.fanout e4)))))

/-- The polar client computes the polar coefficient. -/
theorem polarClient_run (i j : ℕ) (t : QTerm) : polarClient.run ((i, j), t) = polarNat i j t := by
  obtain ⟨b, a, o, o'⟩ := t
  simp only [polarClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    eqoProgram_run, ofFiniteDomain_run, polarNat, eqo]
  cases b <;> simp [and_assoc]

/-- The contribution of a term to the phase at a unit vector. -/
def valClient : Program (ℕ × QTerm) ℕ (prodBitEncoding N_qSysProgram qTermBits) N_qSysProgram := by
  let i := projectFirst N_qSysProgram qTermBits
  let t := projectSecond N_qSysProgram qTermBits
  let b := (projectFirst B_qSysProgram _).comp t
  let a := (projectFirst F4 _).comp ((projectSecond B_qSysProgram _).comp t)
  let o := (projectFirst ON_qSysProgram ON_qSysProgram).comp ((projectSecond F4 _).comp ((projectSecond B_qSysProgram _).comp t))
  let o' := (projectSecond ON_qSysProgram ON_qSysProgram).comp ((projectSecond F4 _).comp ((projectSecond B_qSysProgram _).comp t))
  let e1 := eqoProgram.comp (o.fanout i)
  let e2 := eqoProgram.comp (o'.fanout i)
  exact (ofFiniteDomain (prodBitEncoding B_qSysProgram (prodBitEncoding F4 (prodBitEncoding B_qSysProgram B_qSysProgram))) N_qSysProgram
    fun p : Bool × Fin 4 × Bool × Bool =>
      if p.1 then (if p.2.2.1 && p.2.2.2 then 2 else 0) else if p.2.2.1 then p.2.1.val else 0).comp
    (b.fanout (a.fanout (e1.fanout e2)))

/-- The value client computes the value coefficient. -/
theorem valClient_run (i : ℕ) (t : QTerm) : valClient.run (i, t) = valNat i t := by
  obtain ⟨b, a, o, o'⟩ := t
  simp only [valClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    eqoProgram_run, ofFiniteDomain_run, valNat, eqo]
  cases b <;> simp

/-- A natural number modulo four. -/
def toFin4 : Program ℕ (Fin 4) N_qSysProgram F4 :=
  (ofFiniteDomain (prodBitEncoding B_qSysProgram B_qSysProgram) F4 fun p : Bool × Bool => (if p.1 then 1 else 0) + (if p.2 then 2 else 0)).comp
    (parity.fanout (parity.comp divTwo))

/-- The `Fin 4` program reduces modulo `4`. -/
theorem toFin4_run (n : ℕ) : toFin4.run n = (((n : ℕ) : ZMod 4) : Fin 4) := by
  have h4 : ((n : ℕ) : ZMod 4) = (((n % 2 + 2 * ((n / 2) % 2)) : ℕ) : ZMod 4) := by
    rw [← ZMod.natCast_mod n 4]
    congr 1
    omega
  rw [h4]
  rcases Nat.mod_two_eq_zero_or_one n with a | a <;> rcases Nat.mod_two_eq_zero_or_one (n / 2) with b | b <;>
    simp [toFin4, a, b]

/-- `List.ofFn f` is the map of `g` over the range when `f` and `g` agree. -/
theorem ofFn_eq_map_range {α : Type} {w : ℕ} (f : Fin w → α) (g : ℕ → α) (h : ∀ i : Fin w, f i = g i) :
    List.ofFn f = (List.range w).map g := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact h ⟨i, by simpa using h₁⟩

/-- **The polar form of printed terms at the pairs of unit vectors.** -/
def matrixProgram : Program (List QTerm × ℕ) BooleanMatrix (prodBitEncoding (listBitEncoding qTermBits) U_qSysProgram)
    booleanMatrixEncoding := by
  let TS := listBitEncoding qTermBits
  let entry : Program ((List QTerm × ℕ) × ℕ) Bool (prodBitEncoding (prodBitEncoding TS N_qSysProgram) N_qSysProgram) B_qSysProgram :=
    parity.comp (naturalListSum.comp ((retainedWordRow polarClient).comp
      ((((projectSecond TS N_qSysProgram).comp (projectFirst (prodBitEncoding TS N_qSysProgram) N_qSysProgram)).fanout
        (projectSecond (prodBitEncoding TS N_qSysProgram) N_qSysProgram)).fanout
        ((projectFirst TS N_qSysProgram).comp (projectFirst (prodBitEncoding TS N_qSysProgram) N_qSysProgram)))))
  let row : Program ((List QTerm × List ℕ) × ℕ) (List Bool) (prodBitEncoding (prodBitEncoding TS NL_qSysProgram) N_qSysProgram) Bits_qSysProgram :=
    (retainedWordRow entry).comp
      ((((projectFirst TS NL_qSysProgram).comp (projectFirst (prodBitEncoding TS NL_qSysProgram) N_qSysProgram)).fanout
        (projectSecond (prodBitEncoding TS NL_qSysProgram) N_qSysProgram)).fanout
        ((projectSecond TS NL_qSysProgram).comp (projectFirst (prodBitEncoding TS NL_qSysProgram) N_qSysProgram)))
  let rng := unaryRange.comp (projectSecond TS U_qSysProgram)
  exact (retainedWordRow row).comp (((projectFirst TS U_qSysProgram).fanout rng).fanout rng)

/-- The matrix program computes the terms matrix. -/
theorem matrixProgram_run (ts : List QTerm) (w : ℕ) :
    matrixProgram.run (ts, w) = booleanMatrixOfFn (termsMatrix w ts) := by
  simp only [matrixProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    unaryRange_run, retainedWordRow_run, naturalListSum_run, parity_run, polarClient_run, booleanMatrixOfFn]
  refine (ofFn_eq_map_range _ _ fun i => ?_).symm
  refine ofFn_eq_map_range _ _ fun j => ?_
  rw [termsMatrix_eq]

/-- **The printed terms at the unit vectors.** -/
def phasesProgram : Program (List QTerm × ℕ) (List (Fin 4)) (prodBitEncoding (listBitEncoding qTermBits) U_qSysProgram)
    (listBitEncoding F4) := by
  let TS := listBitEncoding qTermBits
  let client : Program (List QTerm × ℕ) (Fin 4) (prodBitEncoding TS N_qSysProgram) F4 :=
    toFin4.comp (naturalListSum.comp ((retainedWordRow valClient).comp
      ((projectSecond TS N_qSysProgram).fanout (projectFirst TS N_qSysProgram))))
  exact (retainedWordRow client).comp ((projectFirst TS U_qSysProgram).fanout (unaryRange.comp (projectSecond TS U_qSysProgram)))

/-- The phases program computes the terms phases. -/
theorem phasesProgram_run (ts : List QTerm) (w : ℕ) :
    phasesProgram.run (ts, w) = List.ofFn (termsPhases w ts) := by
  simp only [phasesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    unaryRange_run, retainedWordRow_run, naturalListSum_run, valClient_run, toFin4_run]
  refine (ofFn_eq_map_range _ _ fun i => ?_).symm
  rw [termsPhases_eq]

/-- A printed row of a local row at the port variables. -/
def rowClient : Program ((ℕ × List ℕ) × (List Bool × Bool)) BoolParityRow
    (prodBitEncoding (prodBitEncoding U_qSysProgram NL_qSysProgram) (prodBitEncoding Bits_qSysProgram B_qSysProgram)) (prodBitEncoding Bits_qSysProgram B_qSysProgram) :=
  (scatterProgram.comp ((projectFirst (prodBitEncoding U_qSysProgram NL_qSysProgram) (prodBitEncoding Bits_qSysProgram B_qSysProgram)).fanout
    ((projectFirst Bits_qSysProgram B_qSysProgram).comp (projectSecond (prodBitEncoding U_qSysProgram NL_qSysProgram) (prodBitEncoding Bits_qSysProgram B_qSysProgram))))).fanout
    ((projectSecond Bits_qSysProgram B_qSysProgram).comp (projectSecond (prodBitEncoding U_qSysProgram NL_qSysProgram) (prodBitEncoding Bits_qSysProgram B_qSysProgram)))

/-- The row client scatters a row. -/
theorem rowClient_run (w : ℕ) (ids : List ℕ) (r : List Bool × Bool) :
    rowClient.run ((w, ids), r) = (scatter w ids r.1, r.2) := by
  simp [rowClient, scatterProgram_run]

/-- **The printed rows**: the pinned row, then the local rows of every occurrence at its port variables. -/
def rowsProgram : Program (Ctx × QSkel Oc) (List BoolParityRow) (prodBitEncoding cb (qSkelBits ob)) RowsE := by
  let I := prodBitEncoding cb (qSkelBits ob)
  let OL := listBitEncoding (prodBitEncoding ob NL_qSysProgram)
  let c := projectFirst cb (qSkelBits ob)
  let sk := projectSecond cb (qSkelBits ob)
  let w := (projectFirst U_qSysProgram OL).comp sk
  let occs := (projectSecond U_qSysProgram OL).comp sk
  let pin : Program _ BoolParityRow I (prodBitEncoding Bits_qSysProgram B_qSysProgram) :=
    (scatterProgram.comp ((w.fanout (constant I NL_qSysProgram [0])).fanout (constant I Bits_qSysProgram [true]))).fanout
      (constant I B_qSysProgram true)
  let fst := projectFirst (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)
  let snd := projectSecond (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)
  let tab := tblP.comp (((projectFirst cb U_qSysProgram).comp fst).fanout ((projectFirst ob NL_qSysProgram).comp snd))
  let occClient : Program ((Ctx × ℕ) × (Oc × List ℕ)) (List BoolParityRow)
      (prodBitEncoding (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)) RowsE :=
    (retainedWordRow rowClient).comp
      ((((projectSecond cb U_qSysProgram).comp fst).fanout ((projectSecond ob NL_qSysProgram).comp snd)).fanout
        ((projectFirst RowsE Q2).comp tab))
  let rest := (flattenFramedList (prodBitEncoding Bits_qSysProgram B_qSysProgram)).comp ((retainedWordRow occClient).comp
    ((c.fanout w).fanout occs))
  exact (consFramedList (prodBitEncoding Bits_qSysProgram B_qSysProgram)).comp (pin.fanout rest)

/-- The rows program computes the rows of the bit system. -/
theorem rowsProgram_run (c : Ctx) (sk : QSkel Oc) :
    (rowsProgram cb ob tblP).run (c, sk) =
      pinRow sk.1 :: sk.2.flatMap fun oi => (tblP.run (c, oi.1)).1.map fun r => (scatter sk.1 oi.2 r.1, r.2) := by
  simp only [rowsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    retainedWordRow_run, flattenFramedList_run, consFramedList_run, scatterProgram_run, rowClient_run, pinRow,
    List.flatMap_def]

/-- **The printed attachment rows and fixed exponents.** -/
def attsProgram : Program (Ctx × QSkel Oc) (List (List Bool × Fin 4)) (prodBitEncoding cb (qSkelBits ob))
    (listBitEncoding (prodBitEncoding Bits_qSysProgram F4)) := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qSysProgram)
  let c := projectFirst cb (qSkelBits ob)
  let sk := projectSecond cb (qSkelBits ob)
  let w := (projectFirst U_qSysProgram OL).comp sk
  let occs := (projectSecond U_qSysProgram OL).comp sk
  let fst := projectFirst (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)
  let snd := projectSecond (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)
  let tab := tblP.comp (((projectFirst cb U_qSysProgram).comp fst).fanout ((projectFirst ob NL_qSysProgram).comp snd))
  let q2 := (projectSecond RowsE Q2).comp tab
  let att := (projectFirst Bits_qSysProgram Q3).comp q2
  let κ := (projectSecond (listBitEncoding (prodBitEncoding N_qSysProgram N_qSysProgram)) F4).comp ((projectSecond (listBitEncoding F4) Q5).comp
    ((projectSecond F4 Q4).comp ((projectSecond Bits_qSysProgram Q3).comp q2)))
  let attClient : Program ((Ctx × ℕ) × (Oc × List ℕ)) (List Bool × Fin 4)
      (prodBitEncoding (prodBitEncoding cb U_qSysProgram) (prodBitEncoding ob NL_qSysProgram)) (prodBitEncoding Bits_qSysProgram F4) :=
    (scatterProgram.comp ((((projectSecond cb U_qSysProgram).comp fst).fanout ((projectSecond ob NL_qSysProgram).comp snd)).fanout att)).fanout
      κ
  exact (retainedWordRow attClient).comp ((c.fanout w).fanout occs)

/-- The attachments program computes the attachments of the bit system. -/
theorem attsProgram_run (c : Ctx) (sk : QSkel Oc) :
    (attsProgram cb ob tblP).run (c, sk) =
      sk.2.map fun oi => (scatter sk.1 oi.2 (tblP.run (c, oi.1)).2.1, (tblP.run (c, oi.1)).2.2.2.2.2) := by
  simp only [attsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    retainedWordRow_run, scatterProgram_run]

/-- **The program printing the bit system** from a context and printed bit data (Lemma 17.27, Clifford summands): the
width, the printed rows, the polar form and the phase of the printed terms, and the attachment rows with the fixed
exponents, at the local tables returned by `tblP`. -/
def qSysProgram : Program (Ctx × QSkel Oc) QSystem (prodBitEncoding cb (qSkelBits ob)) qSystemFullBits := by
  let OL := listBitEncoding (prodBitEncoding ob NL_qSysProgram)
  let c := projectFirst cb (qSkelBits ob)
  let sk := projectSecond cb (qSkelBits ob)
  let w := (projectFirst U_qSysProgram OL).comp sk
  let occs := (projectSecond U_qSysProgram OL).comp sk
  let terms := (termsProgram cb ob tblP).comp (c.fanout occs)
  let sys := w.fanout (rowsProgram cb ob tblP)
  let packet := (matrixProgram.comp (terms.fanout w)).fanout (phasesProgram.comp (terms.fanout w))
  exact (sys.fanout packet).fanout (attsProgram cb ob tblP)

/-- **The program prints the bit system `qSysOf`** at the local tables returned by the table program. -/
theorem qSysProgram_run (c : Ctx) (sk : QSkel Oc) :
    (qSysProgram cb ob tblP).run (c, sk) = qSysOf (fun o => tblP.run (c, o)) sk := by
  simp only [qSysProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    termsProgram_run, rowsProgram_run, matrixProgram_run, phasesProgram_run, attsProgram_run, qSysOf]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
