module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Complexity.Structured.NaturalSqrt
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The programs of the states of the route at the typed datum

Lemma 14.37, at the typed datum of the route (Lemma 14.24): the transports of the states are read through fixed finite
tables.

A state of the typed datum is a number `M`, read through its current `stateCur cur m₀ M` and its lift
`stateLift V M` (`StateTransportTyped`). The current of a state (`stateCl`) and the transition of a state through a
typed letter (`stateTrT`) read the state only through its **key** (`routeStateKey`): the canonical name of its current
and the number of its lift (`liftNum`, below the number of lifts); the transition reads the typed letter only through
the canonical letter of its untyped letter. The canonical names are finitely many and so are the lifts, so both are
finite tables at the key (`stateCl_eq_key`, `stateTrT_eq_key`); in particular the true transport `κ.tr` is read only
on canonical pairs.

The key is computed from the state by programs: `Nat.unpair` from the integer square root (`unpairProgram`), the canonical
name by a fixed table (`canonNameProgram`), the current of the state from a program deciding the currents (`stateCurProgram`), and
the number of the lift by one comparison (`liftNumProgram`). Hence the current of a state and the transition of a state are
programs (`stateClProgram`, `stateClProgram_run`; `stateTrTP`, `stateTrTP_run`), on every state and every letter. At the route the
currents are the bank letters, a fixed list, decided by a membership table (`memNatProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## Pairs of numbers, membership and canonical names -/

section Numbers

/-- **The unpairing of a number as a program**: the integer square root `s`, then `(n - s², s)` when `n - s² < s`
and `(s, n - s² - s)` otherwise (`Nat.unpair`). -/
def unpairProgram : Program ℕ (ℕ × ℕ) NB (prodBitEncoding NB NB) :=
  let s : Program ℕ ℕ NB NB := naturalSqrt
  let d : Program ℕ ℕ NB NB := subtract.comp ((Program.identity NB).fanout (multiplication.comp (s.fanout s)))
  let b : Program ℕ Bool NB BB := lessThan.comp (d.fanout s)
  (selectByBool (prodBitEncoding NB NB)).comp (b.fanout ((d.fanout s).fanout (s.fanout (subtract.comp (d.fanout s)))))

/-- Running the program `unpairProgram` on `n` returns `Nat.unpair n`. -/
@[simp] theorem unpairProgram_run (n : ℕ) : unpairProgram.run n = Nat.unpair n := by
  simp only [unpairProgram, Program.comp_run, Program.fanout_run, Program.identity_run, naturalSqrt_run,
    multiplication_run, subtract_run, lessThan_run, selectByBool_run, decide_eq_true_eq]
  rfl

/-- **Membership in a fixed list of numbers as a program**: a table with the value `true` at its members. -/
def memNatProgram (l : List ℕ) : Program ℕ Bool NB BB := fixedFiniteValueTableProgram NB BB l (fun _ => true) false

/-- Running the program `memNatProgram l` on `n` returns `decide (n ∈ l)`. -/
@[simp] theorem memNatProgram_run (l : List ℕ) (n : ℕ) : (memNatProgram l).run n = decide (n ∈ l) := by
  unfold memNatProgram
  by_cases hn : n ∈ l
  · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hn, decide_eq_true hn]
  · rw [EvenProg.table_run_of_not_mem _ _ _ _ _ _ hn, decide_eq_false hn]

/-- **The canonical name as a program**: a table keeping the names and sending every other number to the first name. -/
def canonNameProgram (names : List ℕ) : Program ℕ ℕ NB NB := fixedFiniteValueTableProgram NB NB names id (names.headD 0)

/-- Running the program `canonNameProgram names` on `n` returns `canonName names n`. -/
@[simp] theorem canonNameProgram_run (names : List ℕ) (n : ℕ) : (canonNameProgram names).run n = canonName names n := by
  unfold canonNameProgram canonName
  by_cases hn : n ∈ names
  · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hn, ite_eq_left hn, id]
  · rw [EvenProg.table_run_of_not_mem _ _ _ _ _ _ hn, ite_eq_right hn]

/-- The canonical name of a number is a name or the first name. -/
theorem canonName_mem_cons (names : List ℕ) (n : ℕ) : canonName names n ∈ names.headD 0 :: names := by
  unfold canonName
  split_ifs with hn
  · exact List.mem_cons_of_mem _ hn
  · exact List.mem_cons_self

end Numbers

/-! ## The key of a state -/

section Key

variable (V : Type) [Fintype V] [DecidableEq V]

/-- **The number of a lift**: a number below the number of lifts is kept, any other number is read as the number of
the identity (`typedLift` reads it as the identity). -/
def liftNum (k : ℕ) : ℕ := if k < Fintype.card (Equiv.Perm V) then k else typedLiftIndex V 1

/-- The typed lift of the number of a lift is the typed lift. -/
theorem typedLift_liftNum (k : ℕ) : typedLift V (liftNum V k) = typedLift V k := by
  unfold liftNum
  split_ifs with hk
  · rfl
  · rw [typedLift_typedLiftIndex]
    unfold typedLift
    rw [dite_eq_right hk]

/-- The number of a lift is below the number of permutations. -/
theorem liftNum_lt (k : ℕ) : liftNum V k < Fintype.card (Equiv.Perm V) := by
  unfold liftNum
  split_ifs with hk
  · exact hk
  · exact (Fintype.equivFin (Equiv.Perm V) 1).isLt

/-- The number of a lift as a program: one comparison with the number of lifts. -/
def liftNumProgram : Program ℕ ℕ NB NB :=
  (selectByBool NB).comp ((lessThan.comp ((Program.identity NB).fanout
      (constant NB NB (Fintype.card (Equiv.Perm V))))).fanout
    ((Program.identity NB).fanout (constant NB NB (typedLiftIndex V 1))))

/-- Running the program `liftNumProgram V` on `k` returns `liftNum V k`. -/
@[simp] theorem liftNumProgram_run (k : ℕ) : (liftNumProgram V).run k = liftNum V k := by
  simp only [liftNumProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, lessThan_run,
    selectByBool_run, decide_eq_true_eq, liftNum]

variable {V}

/-- **The current of a state as a program**, from a program deciding the currents: the name of the state where it is
a current, the given current `m₀` otherwise. -/
def stateCurProgram (m₀ : ℕ) (curProgram : Program ℕ Bool NB BB) : Program ℕ ℕ NB NB :=
  let n : Program ℕ ℕ NB NB := (projectFirst NB NB).comp unpairProgram
  (selectByBool NB).comp ((curProgram.comp n).fanout (n.fanout (constant NB NB m₀)))

/-- Under `hcur`, running the program `stateCurProgram m₀ curProgram` on `M` returns `stateCur cur m₀ M`. -/
theorem stateCurProgram_run {m₀ : ℕ} {curProgram : Program ℕ Bool NB BB} {cur : ℕ → Prop}
    (hcur : ∀ n, curProgram.run n = true ↔ cur n) (M : ℕ) : (stateCurProgram m₀ curProgram).run M = stateCur cur m₀ M := by
  simp only [stateCurProgram, Program.comp_run, Program.fanout_run, projectFirst_run, unpairProgram_run, constant_run,
    selectByBool_run, stateCur]
  by_cases h : cur (Nat.unpair M).1
  · rw [ite_eq_left ((hcur _).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((hcur _).mp h')), ite_eq_right h]

variable (V) in
/-- **The key of a state**: the canonical name of its current and the number of its lift. -/
def routeStateKey (names : List ℕ) (cur : ℕ → Prop) (m₀ M : ℕ) : ℕ × ℕ :=
  (canonName names (stateCur cur m₀ M), liftNum V (Nat.unpair M).2)

variable (V) in
/-- **The key of a typed letter and a state**: the canonical letter of the untyped letter and the key of the state. -/
def routeLetterKey (names : List ℕ) (cur : ℕ → Prop) (m₀ : ℕ) (y : Letter) (M : ℕ) : Letter × ℕ × ℕ :=
  (canonLetter names (untypeL y), routeStateKey V names cur m₀ M)

variable (V) in
/-- The key of a state as a program. -/
def routeStateKeyProgram (names : List ℕ) (m₀ : ℕ) (curProgram : Program ℕ Bool NB BB) : Program ℕ (ℕ × ℕ) NB
    (prodBitEncoding NB NB) :=
  ((canonNameProgram names).comp (stateCurProgram m₀ curProgram)).fanout ((liftNumProgram V).comp ((projectSecond NB NB).comp unpairProgram))

/-- Under `hcur`, running the program `routeStateKeyProgram V names m₀ curProgram` on `M` returns `routeStateKey
V names cur m₀ M`. -/
theorem routeStateKeyProgram_run {names : List ℕ} {m₀ : ℕ} {curProgram : Program ℕ Bool NB BB} {cur : ℕ → Prop}
    (hcur : ∀ n, curProgram.run n = true ↔ cur n) (M : ℕ) :
    (routeStateKeyProgram V names m₀ curProgram).run M = routeStateKey V names cur m₀ M := by
  simp only [routeStateKeyProgram, Program.comp_run, Program.fanout_run, projectSecond_run, unpairProgram_run, liftNumProgram_run,
    canonNameProgram_run, stateCurProgram_run hcur, routeStateKey]

/-- The canonical letter of the untyped letter of a letter as a program. -/
def canonUntypeProgram (names : List ℕ) : Program Letter Letter EvenProg.letterBits EvenProg.letterBits :=
  ((canonNameProgram names).comp ((projectFirst NB NB).comp (unpairProgram.comp (projectFirst NB BB)))).fanout
    (projectSecond NB BB)

/-- Running the program `canonUntypeProgram names` on `y` returns `canonLetter names (untypeL y)`. -/
@[simp] theorem canonUntypeProgram_run (names : List ℕ) (y : Letter) :
    (canonUntypeProgram names).run y = canonLetter names (untypeL y) := by
  simp only [canonUntypeProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, unpairProgram_run,
    canonNameProgram_run]
  rfl

variable (V) in
/-- The key of a typed letter and a state as a program. -/
def routeLetterKeyProgram (names : List ℕ) (m₀ : ℕ) (curProgram : Program ℕ Bool NB BB) :
    Program (Letter × ℕ) (Letter × ℕ × ℕ) (prodBitEncoding EvenProg.letterBits NB)
      (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB NB)) :=
  ((canonUntypeProgram names).comp (projectFirst EvenProg.letterBits NB)).fanout
    ((routeStateKeyProgram V names m₀ curProgram).comp (projectSecond EvenProg.letterBits NB))

/-- Under `hcur`, running the program `routeLetterKeyProgram V names m₀ curProgram` on `(y, M)` returns
`routeLetterKey V names cur m₀ y M`. -/
theorem routeLetterKeyProgram_run {names : List ℕ} {m₀ : ℕ} {curProgram : Program ℕ Bool NB BB} {cur : ℕ → Prop}
    (hcur : ∀ n, curProgram.run n = true ↔ cur n) (y : Letter) (M : ℕ) :
    (routeLetterKeyProgram V names m₀ curProgram).run (y, M) = routeLetterKey V names cur m₀ y M := by
  simp only [routeLetterKeyProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    canonUntypeProgram_run, routeStateKeyProgram_run hcur, routeLetterKey]

variable (V) in
/-- **The keys of the states**: the canonical names (with the first name) and the numbers of the lifts. -/
def routeStateKeys (names : List ℕ) : List (ℕ × ℕ) :=
  (names.headD 0 :: names).flatMap fun c => (List.range (Fintype.card (Equiv.Perm V))).map fun j => (c, j)

variable (V) in
/-- **The keys of the typed letters and the states**: the letters of the canonical names and the keys of the states. -/
def routeLetterKeys (names : List ℕ) : List (Letter × ℕ × ℕ) :=
  (nameLetters (names.headD 0 :: names)).flatMap fun x => (routeStateKeys V names).map fun k => (x, k)

/-- The state key is a listed state key. -/
theorem routeStateKey_mem (names : List ℕ) (cur : ℕ → Prop) (m₀ M : ℕ) :
    routeStateKey V names cur m₀ M ∈ routeStateKeys V names :=
  List.mem_flatMap.mpr ⟨_, canonName_mem_cons names _, List.mem_map.mpr ⟨_, List.mem_range.mpr (liftNum_lt V _), rfl⟩⟩

/-- The letter key is a listed letter key. -/
theorem routeLetterKey_mem (names : List ℕ) (cur : ℕ → Prop) (m₀ : ℕ) (y : Letter) (M : ℕ) :
    routeLetterKey V names cur m₀ y M ∈ routeLetterKeys V names :=
  List.mem_flatMap.mpr ⟨_, mem_nameLetters.mpr (canonName_mem_cons names _),
    List.mem_map.mpr ⟨_, routeStateKey_mem names cur m₀ M, rfl⟩⟩

end Key

/-! ## The current of a state and the transition of a state -/

section States

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V) (m₀ : ℕ) (curProgram : Program ℕ Bool NB BB)

/-- **The current of a state at its key**: the typed current of the canonical name at the lift of the number. -/
def clOfKey (k : ℕ × ℕ) : Fin (2 * (typedNames V κ.names).length) :=
  TD.lo (typedLetter s (k.1, false) (typedLift V k.2))

/-- **The current of a state is read at its key.** -/
theorem stateCl_eq_key (cur : ℕ → Prop) (M : ℕ) :
    stateCl TD s cur m₀ M = clOfKey TD s (routeStateKey V κ.names cur m₀ M) := by
  simp only [stateCl, clOfKey, routeStateKey, canonLetter, stateLift, typedLift_liftNum]

/-- **The current of a state as a program**: the table of the currents at the keys of the states, at the key of the
state. -/
def stateClProgram : Program ℕ (Fin (2 * (typedNames V κ.names).length)) NB (finBitEncoding _) :=
  (fixedFiniteValueTableProgram (prodBitEncoding NB NB) (finBitEncoding _) (routeStateKeys V κ.names)
    (clOfKey TD s) (clOfKey TD s (0, 0))).comp (routeStateKeyProgram V κ.names m₀ curProgram)

/-- **The program gives the current of every state.** -/
theorem stateClProgram_run {cur : ℕ → Prop} (hcur : ∀ n, curProgram.run n = true ↔ cur n) (M : ℕ) :
    (stateClProgram TD s m₀ curProgram).run M = stateCl TD s cur m₀ M := by
  rw [stateClProgram, Program.comp_run, routeStateKeyProgram_run hcur, stateCl_eq_key TD s m₀ cur M,
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (routeStateKey_mem κ.names cur m₀ M)]

variable (κ) in
/-- **The transition of a state at its key**: the typed name of the true transport of the canonical pair, at the lift
before the canonical letter. -/
def trOfKey (k : Letter × ℕ × ℕ) : ℕ := typedName V (κ.tr k.1 k.2.1) ((s k.1)⁻¹ * typedLift V k.2.2)

/-- **The transition of a state through a typed letter is read at their key.** -/
theorem stateTrT_eq_key (cur : ℕ → Prop) (y : Letter) (M : ℕ) :
    stateTrT κ s cur m₀ y M = trOfKey κ s (routeLetterKey V κ.names cur m₀ y M) := by
  simp only [stateTrT, stateTr, trOfKey, routeLetterKey, routeStateKey, routeTr, stateLift, typedLift_liftNum]

variable (κ) in
/-- **The transition of a state through a typed letter as a program**: the table of the transitions at the keys of
the letters and the states, at their key. -/
def stateTrTP : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB :=
  (fixedFiniteValueTableProgram (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB NB)) NB
    (routeLetterKeys V κ.names) (trOfKey κ s) 0).comp (routeLetterKeyProgram V κ.names m₀ curProgram)

/-- **The program gives the transition of every state through every typed letter.** -/
theorem stateTrTP_run {cur : ℕ → Prop} (hcur : ∀ n, curProgram.run n = true ↔ cur n) (y : Letter) (M : ℕ) :
    (stateTrTP κ s m₀ curProgram).run (y, M) = stateTrT κ s cur m₀ y M := by
  rw [stateTrTP, Program.comp_run, routeLetterKeyProgram_run hcur, stateTrT_eq_key s m₀ cur y M,
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (routeLetterKey_mem κ.names cur m₀ y M)]

end States

end SymPlGH.Record.Direct
