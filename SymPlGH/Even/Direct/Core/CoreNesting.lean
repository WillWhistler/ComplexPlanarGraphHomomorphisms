module

public import SymPlGH.Even.Direct.Core.CoreOps
public import SymPlGH.Even.Direct.PlaneNesting
public import SymPlGH.Bridge.Numeric.NumericMapReachabilityCorrect

/-!
# The program of the nesting record of a drawing

Lemma 14.23: after a move the nesting record lists the least dart of every component of the map of the drawing
(`Macro.nestingOf`). Its darts are the ports of the nodes; the rotation goes around each node (`rotationTable`), the
pairing joins the two ports of a ribbon (`otherPort`). The program computes the two successor tables of the map
(`rotTableProgram`, `pairTableProgram`), the component of every dart by the reachability machine
(`numericMapReachabilityProgram`), and keeps the darts below every dart of their component (`nestingOfProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run leP leP_run notP notP_run
  addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run optCaseE optCaseE_run)

/-! ## Lists of positions -/

/-- The values of the elements of `Fin n` are the range of `n`. -/
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- A list of values of a function of `d.val` is the mapped range. -/
theorem ofFn_val_eq (n : ℕ) (g : ℕ → ℕ) : List.ofFn (fun d : Fin n => g d.val) = (List.range n).map g := by
  rw [List.ofFn_eq_map, ← map_val_finRange, List.map_map]
  rfl

/-- The numeric successor table of `f` is the mapped range of a function agreeing with `f`. -/
theorem succTable_eq (N : ℕ) (f : Fin N → Fin N) (g : ℕ → ℕ) (hg : ∀ d : Fin N, (f d).val = g d.val) :
    numericSuccessorTable f = (List.range N).map g := by
  unfold numericSuccessorTable
  rw [show (fun dart => (f dart).val) = fun dart : Fin N => g dart.val from funext hg]
  exact ofFn_val_eq N g

/-- Mapping after an indexed map is an indexed map. -/
theorem map_mapIdx_eq {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : β → γ) :
    (l.mapIdx f).map g = l.mapIdx fun i a => g (f i a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- The positions of a list. -/
def idxsProgram {A : Type} (eA : BitEncoding A) : Program (List A) (List ℕ) (listBitEncoding eA) (listBitEncoding NB) :=
  (mapFramedList (projectFirst NB eA)).comp (enumerateFramedList eA)

/-- Running the program `idxsProgram eA` on `l` returns `List.range l.length`. -/
@[simp] theorem idxsProgram_run {A : Type} (eA : BitEncoding A) (l : List A) : (idxsProgram eA).run l = List.range l.length := by
  simp only [idxsProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-! ## The successor tables of the map of a drawing -/

/-- The ports of a drawing, in node order. -/
def portNamesAllProgram : Program Macro (List ℕ) MB (listBitEncoding NB) :=
  (flattenFramedList NB).comp ((mapFramedList portNamesProgram).comp
    ((projectSecond ribB VsB).comp (projectSecond WPB (prodBitEncoding ribB VsB))))

/-- Running the program `portNamesAllProgram` on `m` returns `m.portNames`. -/
@[simp] theorem portNamesAllProgram_run (m : Macro) : portNamesAllProgram.run m = m.portNames := by
  have h : portNamesProgram.run = fun v => v.2.map Prod.fst := funext portNamesProgram_run
  simp [portNamesAllProgram, Macro.portNames, List.flatMap, h]

/-- The rotation table of a list of nodes starting at an offset, node by node. -/
theorem rotationTable_eq : ∀ (o : ℕ) (vs : List MacroVertex),
    rotationTable o vs = (vs.mapIdx fun i v => (List.range v.2.length).map fun k =>
      o + ((vs.take i).map (·.2)).flatten.length + (if k + 1 < v.2.length then k + 1 else 0)).flatten
  | _, [] => rfl
  | o, v :: vs => by
      rw [rotationTable, rotationTable_eq (o + v.2.length) vs, List.mapIdx_cons, List.flatten_cons]
      congr 1
      · apply List.map_congr_left
        intro k hk
        have hk' := List.mem_range.mp hk
        simp only [List.take_zero, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
        by_cases h : k + 1 < v.2.length
        · rw [Nat.mod_eq_of_lt h]
          simp [h]
        · have : k + 1 = v.2.length := by omega
          rw [this, Nat.mod_self]
          simp
      · congr 1
        congr 1
        funext i w
        apply List.map_congr_left
        intro k _
        simp only [List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append]
        omega

/-- The rotation list of one node at its position, with the nodes as context. -/
def rotNodeProgram : Program ((ℕ × MacroVertex) × List MacroVertex) (List ℕ) (prodBitEncoding iVB VsB) (listBitEncoding NB) :=
  let i : Program ((ℕ × MacroVertex) × List MacroVertex) ℕ (prodBitEncoding iVB VsB) NB :=
    (projectFirst NB VB).comp (projectFirst iVB VsB)
  let v := foundNode VsB
  let len := nPortsProgram.comp v
  let off : Program ((ℕ × MacroVertex) × List MacroVertex) ℕ (prodBitEncoding iVB VsB) NB :=
    (lengthFramedList NB).comp ((flattenFramedList NB).comp ((mapFramedList portNamesProgram).comp
      ((takeFramedList VB).comp (i.fanout (projectSecond iVB VsB)))))
  let k : Program (ℕ × ((ℕ × MacroVertex) × List MacroVertex)) ℕ (prodBitEncoding NB (prodBitEncoding iVB VsB)) NB :=
    projectFirst NB _
  let ctx : Program (ℕ × ((ℕ × MacroVertex) × List MacroVertex)) ((ℕ × MacroVertex) × List MacroVertex)
      (prodBitEncoding NB (prodBitEncoding iVB VsB)) (prodBitEncoding iVB VsB) := projectSecond NB _
  let entry : Program (ℕ × ((ℕ × MacroVertex) × List MacroVertex)) ℕ (prodBitEncoding NB (prodBitEncoding iVB VsB)) NB :=
    addP (off.comp ctx) (ifProgram (ltP (addP k (constant _ NB 1)) (len.comp ctx)) (addP k (constant _ NB 1))
      (constant _ NB 0))
  let ports : Program ((ℕ × MacroVertex) × List MacroVertex) (List (ℕ × Bool)) (prodBitEncoding iVB VsB)
      (listBitEncoding PortB) :=
    (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp v
  (mapFramedList entry).comp ((attachRetainedToFramedList NB (prodBitEncoding iVB VsB)).comp
    (((idxsProgram PortB).comp ports).fanout (Program.identity _)))

/-- Running the rotation program on a node returns the rotated addresses of its ports. -/
theorem rotNodeProgram_run (i : ℕ) (v : MacroVertex) (vs : List MacroVertex) :
    rotNodeProgram.run ((i,v),vs) = (List.range v.2.length).map fun k =>
      ((vs.take i).map (·.2)).flatten.length + (if k + 1 < v.2.length then k + 1 else 0) := by
  have h : portNamesProgram.run = fun v => v.2.map Prod.fst := funext portNamesProgram_run
  simp only [rotNodeProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    idxsProgram_run, nPortsProgram_run, foundNode, projectFirst_run, projectSecond_run, Program.identity_run, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, addP_run, ifProgram_run, ltP_run, constant_run, Program.comp_run, lengthFramedList_run,
    flattenFramedList_run, mapFramedList_run, takeFramedList_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, h, nPortsProgram_run, foundNode]
  congr 1
  · simp [List.length_flatten, List.map_map, Function.comp_def]
  · by_cases hk : k + 1 < v.2.length <;> simp [hk]

/-- **The rotation table of a drawing**: around every node, each port to the next. -/
def rotationTableP : Program Macro (List ℕ) MB (listBitEncoding NB) :=
  let nodes : Program Macro (List MacroVertex) MB VsB :=
    (projectSecond ribB VsB).comp (projectSecond WPB (prodBitEncoding ribB VsB))
  (flattenFramedList NB).comp ((mapFramedList rotNodeProgram).comp ((attachRetainedToFramedList iVB VsB).comp
    (((enumerateFramedList VB).comp nodes).fanout nodes)))

/-- Running the program `rotationTableP` on `m` returns `rotationTable 0 m.2.2`. -/
@[simp] theorem rotationTableP_run (m : Macro) : rotationTableP.run m = rotationTable 0 m.2.2 := by
  rw [rotationTable_eq]
  simp only [rotationTableP, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run, projectSecond_run, map_mapIdx_eq]
  congr 1
  congr 1
  funext i v
  rw [rotNodeProgram_run]
  apply List.map_congr_left
  intro k _
  omega

/-- **The rotation successor table of the map of a drawing.** -/
def rotTableProgram : Program Macro (List ℕ) MB (listBitEncoding NB) :=
  let n : Program Macro ℕ MB NB := (lengthFramedList NB).comp portNamesAllProgram
  let entry : Program (ℕ × (List ℕ × ℕ)) ℕ (prodBitEncoding NB (prodBitEncoding (listBitEncoding NB) NB)) NB :=
    let d := projectFirst NB (prodBitEncoding (listBitEncoding NB) NB)
    let x := getDP d ((projectFirst (listBitEncoding NB) NB).comp (projectSecond NB _)) 0
    ifProgram (ltP x ((projectSecond (listBitEncoding NB) NB).comp (projectSecond NB _))) x d
  (mapFramedList entry).comp ((attachRetainedToFramedList NB (prodBitEncoding (listBitEncoding NB) NB)).comp
    (((idxsProgram NB).comp portNamesAllProgram).fanout (rotationTableP.fanout n)))

/-- Running the program `rotTableProgram` on `m` returns `numericSuccessorTable m.toMap.rotation`. -/
theorem rotTableProgram_run (m : Macro) : rotTableProgram.run m = numericSuccessorTable m.toMap.rotation := by
  rw [succTable_eq m.toMap.dartCount m.toMap.rotation (fun d => if (rotationTable 0 m.2.2).getD d 0 < m.toMap.dartCount
      then (rotationTable 0 m.2.2).getD d 0 else d) (fun d => by
    show (toDart ((rotationTable 0 m.2.2).getD d.val 0) d).val = _
    unfold toDart
    split <;> simp_all)]
  simp only [rotTableProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    idxsProgram_run, lengthFramedList_run, portNamesAllProgram_run, rotationTableP_run, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [ifProgram_run, ltP_run, getDP_run, Macro.toMap]

/-- The other port of the ribbon of a port, from the names of the ports. -/
def otherProgram : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB (listBitEncoding NB)) NB :=
  let d := projectFirst NB (listBitEncoding NB)
  let ns := projectSecond NB (listBitEncoding NB)
  let test : Program (ℕ × (ℕ × List ℕ)) Bool (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding NB))) BB :=
    let j := projectFirst NB (prodBitEncoding NB (listBitEncoding NB))
    let dd := (projectFirst NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB)))
    let nss := (projectSecond NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB)))
    bandProgram (notP (eqP j dd)) (eqP (getDP j nss 0) (getDP dd nss 0))
  optCaseE ((selectOptionalFramedList NB).comp ((constant _ NB 0).fanout
      ((mapFramedList (projectFirst NB (prodBitEncoding NB (listBitEncoding NB)))).comp
        ((filterFramedList test).comp ((attachRetainedToFramedList NB (prodBitEncoding NB (listBitEncoding NB))).comp
          (((idxsProgram NB).comp ns).fanout (Program.identity _)))))))
    (projectFirst NB _) d

/-- Running the program `otherProgram` on `(d,ns)` returns `otherPort ns d`. -/
theorem otherProgram_run (d : ℕ) (ns : List ℕ) : otherProgram.run (d,ns) = otherPort ns d := by
  have hpf : (projectFirst NB (prodBitEncoding NB (listBitEncoding NB))).run = Prod.fst := funext fun _ => rfl
  simp only [otherProgram, optCaseE_run, Program.comp_run, Program.fanout_run, constant_run, selectOptionalFramedList_run,
    mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run, idxsProgram_run, projectFirst_run,
    projectSecond_run, Program.identity_run, hpf]
  rw [filter_attach]
  have ht : (fun j => (bandProgram (notP (eqP (projectFirst NB (prodBitEncoding NB (listBitEncoding NB)))
      ((projectFirst NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB))))))
      (eqP (getDP (projectFirst NB (prodBitEncoding NB (listBitEncoding NB)))
        ((projectSecond NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB)))) 0)
        (getDP ((projectFirst NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB))))
          ((projectSecond NB _).comp (projectSecond NB (prodBitEncoding NB (listBitEncoding NB)))) 0))).run (j,(d,ns))) =
      fun j => decide (j ≠ d ∧ ns.getD j 0 = ns.getD d 0) := by
    funext j
    simp only [bandProgram_run, notP_run, eqP_run, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run]
    by_cases h1 : j = d <;> by_cases h2 : ns.getD j 0 = ns.getD d 0 <;> simp [h1, h2]
  rw [ht, ← List.head?_eq_getElem?, List.head?_filter, otherPort]
  cases List.find? _ (List.range ns.length) <;> rfl

/-- **The pairing successor table of the map of a drawing**: the other port of the ribbon of every port. -/
def pairTableProgram : Program Macro (List ℕ) MB (listBitEncoding NB) :=
  let entry : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB (listBitEncoding NB)) NB :=
    ifProgram (ltP otherProgram ((lengthFramedList NB).comp (projectSecond NB (listBitEncoding NB)))) otherProgram
      (projectFirst NB (listBitEncoding NB))
  (mapFramedList entry).comp ((attachRetainedToFramedList NB (listBitEncoding NB)).comp
    (((idxsProgram NB).comp portNamesAllProgram).fanout portNamesAllProgram))

/-- Running the program `pairTableProgram` on `m` returns `numericSuccessorTable m.toMap.pairing`. -/
theorem pairTableProgram_run (m : Macro) : pairTableProgram.run m = numericSuccessorTable m.toMap.pairing := by
  rw [succTable_eq m.toMap.dartCount m.toMap.pairing (fun d => if otherPort m.portNames d < m.toMap.dartCount
      then otherPort m.portNames d else d) (fun d => by
    show (toDart (otherPort m.portNames d.val) d).val = _
    unfold toDart
    split <;> simp_all)]
  simp only [pairTableProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    idxsProgram_run, lengthFramedList_run, portNamesAllProgram_run, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [ifProgram_run, ltP_run, otherProgram_run, Macro.toMap]

/-! ## The nesting record -/

/-- The test of the least dart of its component, from the two successor tables. -/
def minTestProgram : Program (ℕ × (List ℕ × List ℕ)) Bool (prodBitEncoding NB (prodBitEncoding (listBitEncoding NB)
    (listBitEncoding NB))) BB :=
  let c := projectFirst NB (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB))
  let reach : Program (ℕ × (List ℕ × List ℕ)) (List ℕ) (prodBitEncoding NB (prodBitEncoding (listBitEncoding NB)
      (listBitEncoding NB))) (listBitEncoding NB) :=
    numericMapReachabilityProgram.comp ((projectSecond NB _).fanout c)
  allBoolFramedListProgram.comp ((mapFramedList (leP (projectSecond NB NB) (projectFirst NB NB))).comp
    ((attachRetainedToFramedList NB NB).comp (reach.fanout c)))

/-- The minimum test holds exactly when `c` is at most every reachable dart. -/
theorem minTestProgram_true (c : ℕ) (tables : List ℕ × List ℕ) :
    minTestProgram.run (c,tables) = true ↔ ∀ x ∈ numericMapReachabilityProgram.run (tables,c), c ≤ x := by
  simp only [minTestProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    projectFirst_run, projectSecond_run, List.map_map]
  rw [allBoolFramedListProgram_eq_true_iff]
  constructor
  · intro h x hx
    have h1 := h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp only [Function.comp, leP_run, projectFirst_run, projectSecond_run] at h1
    exact of_decide_eq_true h1
  · intro h b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    simp only [Function.comp, leP_run, projectFirst_run, projectSecond_run]
    exact decide_eq_true (h x hx)

/-- **The nesting record of a drawing** (`Macro.nestingOf`): the least dart of every component. -/
def nestingOfProgram : Program Macro (List NestingEntry) MB
    (listBitEncoding (prodBitEncoding natBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))) :=
  let tables : Program Macro (List ℕ × List ℕ) MB (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB)) :=
    rotTableProgram.fanout pairTableProgram
  let kept := (mapFramedList (projectFirst NB (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB)))).comp
    ((filterFramedList minTestProgram).comp ((attachRetainedToFramedList NB _).comp
      (((idxsProgram NB).comp portNamesAllProgram).fanout tables)))
  (mapFramedList ((Program.identity NB).fanout (constant NB (optionBitEncoding (prodBitEncoding NB NB)) none))).comp kept

/-- Every dart reachable from a start is a dart of the code. -/
theorem reach_valid (code : MapCode) (start : Fin code.dartCount) :
    ∀ x ∈ numericMapReachabilityProgram.run ((numericSuccessorTable code.rotation,
      numericSuccessorTable code.pairing), start.val), x < code.dartCount := by
  rw [numericMapReachabilityProgram_run, numericSuccessorTable_length]
  exact (numericMapReachRounds_mapCode code start code.dartCount).2.1

/-- A dart is the minimum of its component exactly when it is at most every reachable dart. -/
theorem isComponentMinimum_iff (code : MapCode) (c : Fin code.dartCount) :
    code.IsComponentMinimum c ↔ ∀ x ∈ numericMapReachabilityProgram.run ((numericSuccessorTable code.rotation,
      numericSuccessorTable code.pairing), c.val), c.val ≤ x := by
  constructor
  · intro h x hx
    have hlt := reach_valid code c x hx
    exact h ⟨x,hlt⟩ ((numericMapReachabilityProgram_mapCode_mem code c ⟨x,hlt⟩).mp hx)
  · intro h t ht
    exact h t.val ((numericMapReachabilityProgram_mapCode_mem code c t).mpr ht)

/-- Running the program `nestingOfProgram` on `m` returns `m.nestingOf`. -/
@[simp] theorem nestingOfProgram_run (m : Macro) : nestingOfProgram.run m = m.nestingOf := by
  have hpf : (projectFirst NB (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB))).run = Prod.fst :=
    funext fun _ => rfl
  simp only [nestingOfProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, filterFramedList_run,
    attachRetainedToFramedList_run, idxsProgram_run, portNamesAllProgram_run, hpf, rotTableProgram_run, pairTableProgram_run]
  rw [filter_attach]
  unfold Macro.nestingOf
  have hn : m.toMap.dartCount = m.portNames.length := rfl
  rw [← hn, ← map_val_finRange, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro c _
  simp only [Function.comp]
  rw [Bool.eq_iff_iff, minTestProgram_true, decide_eq_true_iff, isComponentMinimum_iff]

end SymPlGH.Record.Direct.CoreProg
