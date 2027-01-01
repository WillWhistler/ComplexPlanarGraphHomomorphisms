module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerRowsMap
public import SymPlGH.Paper.Witnesses.OneFaceScheduleTablesProgram

/-!
# The tables of the map of rotation rows, in polynomial time

The rows are read as lists of pairs `(e, b)`, one list per vertex. A program prints the
two successor tables of the numbered map of the rows: for every dart number, the number of
the next dart in its row, and the number of the reversed dart.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source SymPlGH.Record
open PlanarHom.RadialPotts.Assembly (dartIndexEquiv dartIndexEquiv_val dartIndex)

/-! ### The tables as functions of the rows -/

/-- Every numbered dart of the rows with the next dart of its row. -/
def rawRowsSuccessorPairs (rows : List (List (ℕ × Bool))) : List (ℕ × ℕ) :=
  rows.flatMap fun row => rowSuccessors (row.map rawDartNumber)

/-- The rotation table read from the rows. -/
def rawRowsRotationTable (rows : List (List (ℕ × Bool))) : List ℕ :=
  (List.range rows.flatten.length).map fun d =>
    ((rawRowsSuccessorPairs rows).map Prod.snd)[((rawRowsSuccessorPairs rows).map Prod.fst).idxOf
        d]?.getD 0

/-- The reversal of dart numbers, `2e ↔ 2e + 1`. -/
def reverseDartNumber (d : ℕ) : ℕ := if d % 2 = 1 then 2 * (d / 2) else 2 * (d / 2) + 1

/-- The reversal table read from the rows. -/
def rawRowsPairingTable (rows : List (List (ℕ × Bool))) : List ℕ :=
  (List.range rows.flatten.length).map reverseDartNumber

/-- Both tables read from the rows. -/
def rawRowsTables (rows : List (List (ℕ × Bool))) : List ℕ × List ℕ :=
  (rawRowsRotationTable rows, rawRowsPairingTable rows)

/-! ### The tables are those of the map -/

variable {n m : ℕ} {G : PlanarHom.MultiGraph (Fin n) (Fin m)}

/-- The rows in the input format: a dart `(e, b)` as the pair of the number of `e` and `b`. -/
def rawRows (R : RotationRows G) : List (List (ℕ × Bool)) :=
  (List.ofFn R.row).map (List.map fun a => (a.1.val, a.2))

private theorem raw_number (a : Dart (Fin m)) :
    rawDartNumber (a.1.val, a.2) = (dartIndexEquiv m a).val := by
  rw [dartIndexEquiv_val]
  rfl

private theorem rawRowsSuccessorPairs_eq (R : RotationRows G) :
    rawRowsSuccessorPairs (rawRows R) = (List.ofFn fun v =>
      rowSuccessors ((R.row v).map fun a => (dartIndexEquiv m a).val)).flatten := by
  rw [rawRowsSuccessorPairs, rawRows, List.flatMap_def, List.map_ofFn, List.map_ofFn]
  congr 2
  funext v
  simp only [Function.comp_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact raw_number a

private theorem number_injective : Function.Injective fun a : Dart (Fin m) =>
    (dartIndexEquiv m a).val :=
  fun _ _ h => (dartIndexEquiv m).injective (Fin.ext h)

private theorem rawRowsSuccessorPairs_keys_nodup (R : RotationRows G) :
    ((rawRowsSuccessorPairs (rawRows R)).map Prod.fst).Nodup := by
  rw [rawRowsSuccessorPairs_eq, List.map_flatten, List.map_ofFn]
  simp only [Function.comp_def, map_fst_rowSuccessors]
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
    exact List.Nodup.map number_injective (R.nodup v)
  · rw [List.pairwise_ofFn]
    intro v w hvw x hx hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hx'
    have hab' : b = a := number_injective hab
    subst hab'
    have h1 := (R.mem v b).mp ha
    have h2 := (R.mem w b).mp hb
    exact absurd (h1.symm.trans h2) (ne_of_lt hvw)

private theorem rawRowsSuccessorPairs_mem (R : RotationRows G) (a : Dart (Fin m)) :
    ((dartIndexEquiv m a).val, (dartIndexEquiv m (R.rotation a)).val) ∈
      rawRowsSuccessorPairs (rawRows R) := by
  rw [rawRowsSuccessorPairs_eq]
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨(G.dartPair a).1, rfl⟩, ?_⟩
  have hnd : ((R.row (G.dartPair a).1).map fun a => (dartIndexEquiv m a).val).Nodup :=
    List.Nodup.map number_injective (R.nodup _)
  have hmem : (dartIndexEquiv m a).val ∈ (R.row (G.dartPair a).1).map
      fun a => (dartIndexEquiv m a).val :=
    List.mem_map.mpr ⟨a, (R.mem _ a).mpr rfl, rfl⟩
  have h := mem_rowSuccessors hnd hmem
  have hf : ((R.row (G.dartPair a).1).map fun a => (dartIndexEquiv m a).val).formPerm
      (dartIndexEquiv m a).val = (dartIndexEquiv m (R.rotation a)).val := by
    rw [formPerm_map_apply (fun a => (dartIndexEquiv m a).val) number_injective]
    rfl
  rwa [hf] at h

/-- The rows list every dart once: their concatenation has `2m` entries. -/
theorem rawRows_flatten_length (R : RotationRows G) : (rawRows R).flatten.length = 2 * m := by
  classical
  have hlen : (rawRows R).flatten.length = (List.ofFn R.row).flatten.length := by
    rw [rawRows, ← List.map_flatten, List.length_map]
  have nodup : (List.ofFn R.row).flatten.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
      exact R.nodup v
    · rw [List.pairwise_ofFn]
      intro v w hvw x hx hx'
      exact absurd (((R.mem v x).mp hx).symm.trans ((R.mem w x).mp hx')) (ne_of_lt hvw)
  have all : (List.ofFn R.row).flatten.toFinset = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro a
    exact List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨(G.dartPair a).1, rfl⟩, (R.mem _ a).mpr rfl⟩)
  rw [hlen, ← List.toFinset_card_of_nodup nodup, all, Finset.card_univ]
  simp [Dart, Fintype.card_prod, Nat.mul_comm]

/-- **The tables read from the rows are the tables of their map.** -/
theorem rawRowsTables_eq (R : RotationRows G) :
    rawRowsTables (rawRows R) = numericCheckerboardTables (rowsMap R) := by
  have range : List.range (rawRows R).flatten.length =
      List.ofFn fun d : Fin (rowsMap R).dartCount => d.val := by
    rw [rawRows_flatten_length]
    apply List.ext_getElem (by simp [rowsMap])
    intro i h1 h2
    simp
  unfold rawRowsTables numericCheckerboardTables
  congr 1
  · rw [rawRowsRotationTable, range, List.map_ofFn]
    unfold numericSuccessorTable
    congr 1
    funext d
    simp only [Function.comp_apply]
    obtain ⟨a, rfl⟩ := (rowsDartNumber R).surjective d
    exact (lookup_of_mem (rawRowsSuccessorPairs_keys_nodup R)
        (rawRowsSuccessorPairs_mem R a)).trans
      (congrArg Fin.val (rowsMap_rotation R a).symm)
  · rw [rawRowsPairingTable, range, List.map_ofFn]
    unfold numericSuccessorTable
    congr 1
    funext d
    simp only [Function.comp_apply]
    obtain ⟨a, rfl⟩ := (rowsDartNumber R).surjective d
    rw [rowsMap_pairing]
    obtain ⟨e, b⟩ := a
    change reverseDartNumber (dartIndexEquiv m (e, b)).val = (dartIndexEquiv m (e, !b)).val
    rw [dartIndexEquiv_val, dartIndexEquiv_val]
    cases b <;> simp [reverseDartNumber, PlanarHom.RadialPotts.Assembly.dartIndex]
    omega

/-! ### The program -/

abbrev N_ordinaryEulerRowsTables := natBitEncoding
private abbrev B := boolBitEncoding
abbrev LN_ordinaryEulerRowsTables := listBitEncoding natBitEncoding
abbrev OrdinaryEulerRowsTables.EB := prodBitEncoding natBitEncoding natBitEncoding
open OrdinaryEulerRowsTables
abbrev OrdinaryEulerRowsTables.DB := prodBitEncoding natBitEncoding boolBitEncoding
abbrev OrdinaryEulerRowsTables.TB := prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)

/-- The encoding of the rows: a list of lists of pairs of a number and a bit. -/
abbrev rawRowsBits : BitEncoding (List (List (ℕ × Bool))) := listBitEncoding (listBitEncoding DB)

def successorPairsProgram :
    Program (List (List (ℕ × Bool))) (List (ℕ × ℕ)) rawRowsBits (listBitEncoding EB) :=
  (flattenFramedList EB).comp ((mapFramedList rowSuccProgram).comp
    (mapFramedList (mapFramedList dartNumberProgram)))

private theorem successorPairsProgram_run (rows : List (List (ℕ × Bool))) :
    successorPairsProgram.run rows = rawRowsSuccessorPairs rows := by
  simp only [successorPairsProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
    List.map_map, rawRowsSuccessorPairs, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowSuccProgram_run]
  rfl

def dartRangeProgram : Program (List (List (ℕ × Bool))) (List ℕ) rawRowsBits LN_ordinaryEulerRowsTables :=
  (mapFramedList (projectFirst N_ordinaryEulerRowsTables DB)).comp ((enumerateFramedList DB).comp (flattenFramedList DB))

private theorem dartRangeProgram_run (rows : List (List (ℕ × Bool))) :
    dartRangeProgram.run rows = List.range rows.flatten.length := by
  simp only [dartRangeProgram, Program.comp_run, mapFramedList_run, enumerateFramedList_run,
    flattenFramedList_run]
  exact map_fst_mapIdx_pair _

def rawRotationTableProgram : Program (List (List (ℕ × Bool))) (List ℕ) rawRowsBits LN_ordinaryEulerRowsTables :=
  (retainedWordRow lookupClient).comp
    ((((mapFramedList (projectFirst N_ordinaryEulerRowsTables N_ordinaryEulerRowsTables)).comp successorPairsProgram).fanout
      ((mapFramedList (projectSecond N_ordinaryEulerRowsTables N_ordinaryEulerRowsTables)).comp successorPairsProgram)).fanout dartRangeProgram)

private theorem rawRotationTableProgram_run (rows : List (List (ℕ × Bool))) :
    rawRotationTableProgram.run rows = rawRowsRotationTable rows := by
  simp only [rawRotationTableProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
    mapFramedList_run, dartRangeProgram_run, successorPairsProgram_run, lookupClient,
    swapProduct_run, firstValueForKey_run, rawRowsRotationTable]
  rfl

def reverseNumberProgram : Program ℕ ℕ N_ordinaryEulerRowsTables N_ordinaryEulerRowsTables :=
  ((selectByBool N_ordinaryEulerRowsTables).comp (parity.fanout ((add.comp (divTwo.fanout divTwo)).fanout
    (twoMulAddOne.comp divTwo)))).transport reverseDartNumber (by
      intro d
      simp only [Program.comp_run, Program.fanout_run, selectByBool_run, parity_run, add_run,
        divTwo_run, twoMulAddOne_run, reverseDartNumber]
      by_cases h : d % 2 = 1 <;> simp [h, two_mul])

def OrdinaryEulerRowsTables.rawPairingTableProgram : Program (List (List (ℕ × Bool))) (List ℕ) rawRowsBits LN_ordinaryEulerRowsTables :=
  (mapFramedList reverseNumberProgram).comp dartRangeProgram

private theorem rawPairingTableProgram_run (rows : List (List (ℕ × Bool))) :
    rawPairingTableProgram.run rows = rawRowsPairingTable rows := by
  simp only [rawPairingTableProgram, Program.comp_run, mapFramedList_run, dartRangeProgram_run,
    rawRowsPairingTable]
  rfl

/-- **The tables program**: reads the rows and prints the rotation and reversal tables. -/
def rowsTablesProgram : Program (List (List (ℕ × Bool))) (List ℕ × List ℕ) rawRowsBits TB :=
  rawRotationTableProgram.fanout rawPairingTableProgram

theorem rowsTablesProgram_run (rows : List (List (ℕ × Bool))) :
    rowsTablesProgram.run rows = rawRowsTables rows := by
  simp only [rowsTablesProgram, Program.fanout_run, rawRotationTableProgram_run,
      rawPairingTableProgram_run,
    rawRowsTables]

/-- **On the rows of a rotation system the program prints the tables of its map.** -/
theorem rowsTablesProgram_run_rows (R : RotationRows G) :
    rowsTablesProgram.run (rawRows R) = numericCheckerboardTables (rowsMap R) := by
  rw [rowsTablesProgram_run, rawRowsTables_eq]

end SymPlGH.Paper.Witnesses

end
