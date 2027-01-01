module

public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeTables

/-!
# The test of the read table at a transport, as a program

Lemma 14.36 (the test of the read table is free of the tuple), Lemma 14.37,
read at the lifts of the letters (Lemma 14.36).

At the frame of a transport node, whose source port word is `Y₀` followed by the current `N₀`, the test asks that the
column is reached at the right lift and that the read table at the last letter of the port word, typed at the lift
after `Y₀`, has a ledger value at the column and the value. That lift is the right lift moved back by the
permutation of the last letter alone (`lift_lastCur`), so the test reads only the right lift, the column, the slot,
the value and the letter of `N₀`, and is one finite table over the right lift and that letter (`okvProgram`, `okvP_run`).

The letter of the last current of a port word is read off the word program by one pass, which lists for every node
the letters of the last currents of its word and of its dual (`lastCursTable`, `lastCursTableProgram`); both are
letters of a finite alphabet, so the pass is polynomial. At the environment of the route the port of a node is read
off the tokens of its expression and the letter of the last current off the pass over the erased program
(`routeEndProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB
  eraseProgram eraseProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run tokensP tokensP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

section Lift

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H)

/-- **The lift of the last letter of a port word after the rest of the word** is the right lift moved back by the
permutation of that letter: the rest of the word and the left lift of the whole word cancel. -/
theorem lift_lastCur (Y₀ : List (Fin n)) (x : Fin n) (ρ : H) :
    wordPerm T.σ Y₀ * leftLift T.σ (Y₀ ++ [x]) ρ = (T.σ x)⁻¹ * ρ := by
  rw [leftLift, wordPerm_append]
  simp [wordPerm, mul_assoc]

end Lift

/-! ## The letters of the last currents of the words of a word program -/

section LastCurs

variable {n : ℕ} (lo : (ℕ × Bool) → Fin n)

/-- The letters of the last currents of a word and of its dual. -/
abbrev LastCurs (n : ℕ) := Option (Fin n) × Option (Fin n)

/-- **The letters of the last currents of a word and of its dual**, none at the empty word. -/
def wordLastCurs (w : Word) : LastCurs n :=
  (w.getLast?.map fun x => lo (x.1, false), (WordNode.dualWord w).getLast?.map fun x => lo (x.1, false))

/-- **The letters of the last currents of a node** from those of the earlier nodes. -/
def nodeLastCurs (acc : List (LastCurs n)) : WordNode ℕ ℕ → LastCurs n
  | .empty => (none, none)
  | .letter a _ => (some (lo (a, false)), some (lo (a, false)))
  | .cat x y => ((acc.getD y (none, none)).1.or (acc.getD x (none, none)).1,
      (acc.getD x (none, none)).2.or (acc.getD y (none, none)).2)
  | .dual x => ((acc.getD x (none, none)).2, (acc.getD x (none, none)).1)

/-- One node of the word program: its letters appended. -/
def lastCursStep (acc : List (LastCurs n)) (node : WordNode ℕ ℕ) : List (LastCurs n) :=
  acc ++ [nodeLastCurs lo acc node]

/-- The last currents at an index are those of the word there. -/
theorem getD_map_wordLastCurs (acc : List Word) (i : ℕ) :
    (acc.map (wordLastCurs lo)).getD i (none, none) = wordLastCurs lo (acc.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? <;> rfl

/-- The node last currents on those of the words are those of the read word. -/
theorem nodeLastCurs_read (acc : List Word) (node : WordNode ℕ ℕ) :
    nodeLastCurs lo (acc.map (wordLastCurs lo)) node = wordLastCurs lo (node.read fun i => acc.getD i []) := by
  cases node with
  | empty => rfl
  | letter a o =>
      simp [nodeLastCurs, wordLastCurs, WordNode.read, WordNode.dualWord]
  | cat x y =>
      simp only [nodeLastCurs, getD_map_wordLastCurs, wordLastCurs, WordNode.read, List.getLast?_append, Option.map_or,
        WordNode.dualWord_append]
  | dual x =>
      simp only [nodeLastCurs, getD_map_wordLastCurs, wordLastCurs, WordNode.read, dualWord_dualWord]

/-- Folding the last current step computes the last currents of the words of the program. -/
theorem foldl_lastCursStep : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (lastCursStep lo) (acc.map (wordLastCurs lo)) = (WordProgram.readsFrom acc ws).map (wordLastCurs lo)
  | [], _ => rfl
  | n :: rest, acc => by
      rw [List.foldl_cons, WordProgram.readsFrom, ← foldl_lastCursStep rest]
      congr 1
      simp [lastCursStep, nodeLastCurs_read]

/-- **The table of the letters of the last currents of the words of a word program and of their duals.** -/
def lastCursTable (ws : WordProgram) : List (LastCurs n) := ws.foldl (lastCursStep lo) []

/-- The last current table at an index is the pair of last currents of the word there. -/
theorem lastCursTable_getD (ws : WordProgram) (i : ℕ) :
    (lastCursTable lo ws).getD i (none, none) = wordLastCurs lo (ws.word i) := by
  have h := foldl_lastCursStep lo ws []
  simp only [List.map_nil] at h
  rw [lastCursTable, h, getD_map_wordLastCurs]
  rfl

/-- **The letter of the last current of a port word**, read off the table. -/
def portLastCur (tab : List (LastCurs n)) (p : ℕ × Bool) : Option (Fin n) :=
  if p.2 then (tab.getD p.1 (none, none)).2 else (tab.getD p.1 (none, none)).1

/-- The last current of a port is the current of the last letter of its port word. -/
theorem portLastCur_lastCursTable (ws : WordProgram) (p : ℕ × Bool) :
    portLastCur (lastCursTable lo ws) p = (portWordAt ws p).getLast?.map fun x => lo (x.1, false) := by
  unfold portLastCur portWordAt
  rw [lastCursTable_getD]
  cases p.2 <;> rfl

/-- **The letter of the last current of a port word ending with the current `N₀`.** -/
theorem portLastCur_of_eq (ws : WordProgram) (p : ℕ × Bool) {Y₀ : Word} {N₀ : ℕ}
    (hw : portWordAt ws p = Y₀ ++ [(N₀, false)]) : portLastCur (lastCursTable lo ws) p = some (lo (N₀, false)) := by
  rw [portLastCur_lastCursTable, hw, List.getLast?_append]
  rfl

end LastCurs

/-! ## The pass as a program -/

section EndsProgram

variable {n : ℕ} (lo : (ℕ × Bool) → Fin n) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (lo x).val)

/-- The encoding of the letters of a node. -/
abbrev lastCursBits (n : ℕ) : BitEncoding (LastCurs n) := finTypeBits (LastCurs n)

/-- The encoding of the table. -/
abbrev lastCursTabBits (n : ℕ) : BitEncoding (List (LastCurs n)) := listBitEncoding (lastCursBits n)

/-- The letter of a number below `n`, none above. -/
def finOfNat (k : ℕ) : Option (Fin n) := if h : k < n then some ⟨k, h⟩ else none

/-- The letter of a number, as a program. -/
def finOfNatProgram : Program ℕ (Option (Fin n)) NB (optionBitEncoding (finBitEncoding n)) :=
  (firstOptionalValueForKey NB (finBitEncoding n)).comp ((Program.identity NB).fanout
    ((constant NB (listBitEncoding NB) (List.range n)).fanout
      (constant NB (listBitEncoding (finBitEncoding n)) (List.ofFn fun i : Fin n => i))))

/-- Running the program `finOfNatProgram (n := n)` on `a` returns `finOfNat a`. -/
theorem finOfNatProgram_run (a : ℕ) : (finOfNatProgram (n := n)).run a = finOfNat a := by
  simp only [finOfNatProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstOptionalValueForKey_run, finOfNat]
  by_cases h : a < n
  · have hi : (List.range n).idxOf a = a := by
      have := (List.nodup_range (n := n)).idxOf_getElem a (by simpa using h)
      simpa using this
    simp [hi, h]
  · simp [h]

/-- **The letters of a node** from the table so far and its code, as a program. -/
def nodeLastCursProgram : Program (List (LastCurs n) × (ℕ × ℕ × ℕ)) (LastCurs n)
    (prodBitEncoding (lastCursTabBits n) CodeB) (lastCursBits n) :=
  let I := prodBitEncoding (lastCursTabBits n) CodeB
  let tab : Program _ (List (LastCurs n)) I (lastCursTabBits n) := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB := projectSecond (lastCursTabBits n) CodeB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let lt : Program _ (Option (Fin n)) I (optionBitEncoding (finBitEncoding n)) :=
    finOfNatProgram.comp (letterP.comp (a.fanout (constant I BB false)))
  let get (i : Program _ ℕ I NB) : Program _ (LastCurs n) I (lastCursBits n) :=
    (selectFramedListGetD (lastCursBits n) (none, none)).comp (i.fanout tab)
  let combine : Program (LastCurs n × LastCurs n) (LastCurs n) (prodBitEncoding (lastCursBits n) (lastCursBits n))
      (lastCursBits n) :=
    ofFiniteDomain _ _ fun p => (p.2.1.or p.1.1, p.1.2.or p.2.2)
  let swap : Program (LastCurs n) (LastCurs n) (lastCursBits n) (lastCursBits n) :=
    ofFiniteDomain _ _ fun p => (p.2, p.1)
  let toEnds : Program (Option (Fin n)) (LastCurs n) (optionBitEncoding (finBitEncoding n)) (lastCursBits n) :=
    ofFiniteDomain _ _ fun o => (o, o)
  let letterR : Program _ (LastCurs n) I (lastCursBits n) := toEnds.comp lt
  let catR : Program _ (LastCurs n) I (lastCursBits n) := combine.comp ((get a).fanout (get c))
  let dualR : Program _ (LastCurs n) I (lastCursBits n) := swap.comp (get a)
  ifProgram (isTag 1) letterR (ifProgram (isTag 2) letterR (ifProgram (isTag 3) catR (ifProgram (isTag 4) dualR
    (constant I (lastCursBits n) (none, none)))))

/-- The letters of a node from its code. -/
def nodeLastCursCode (acc : List (LastCurs n)) (c : ℕ × ℕ × ℕ) : LastCurs n :=
  if c.1 = 1 then nodeLastCurs lo acc (.letter c.2.1 false)
  else if c.1 = 2 then nodeLastCurs lo acc (.letter c.2.1 true)
  else if c.1 = 3 then nodeLastCurs lo acc (.cat c.2.1 c.2.2)
  else if c.1 = 4 then nodeLastCurs lo acc (.dual c.2.1)
  else nodeLastCurs lo acc .empty

/-- The node last currents on a node code are those on the node. -/
theorem nodeLastCursCode_code (acc : List (LastCurs n)) (x : WordNode ℕ ℕ) :
    nodeLastCursCode lo acc (wordNodeCode x) = nodeLastCurs lo acc x := by
  rcases x with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl

include letter_run in
/-- Running the program `nodeLastCursProgram letterP` on `(acc, c)` returns `nodeLastCursCode lo acc
c`. -/
theorem nodeLastCursProgram_run (acc : List (LastCurs n)) (c : ℕ × ℕ × ℕ) :
    (nodeLastCursProgram letterP).run (acc, c) = nodeLastCursCode lo acc c := by
  obtain ⟨t, a, b⟩ := c
  have hlt : finOfNat (n := n) (letterP.run (a, false)) = some (lo (a, false)) := by
    rw [letter_run]
    simp [finOfNat]
  simp only [nodeLastCursProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, ofFiniteDomain_run, finOfNatProgram_run, hlt,
    nodeLastCursCode]
  by_cases h1 : t = 1
  · subst h1; simp [nodeLastCurs]
  · by_cases h2 : t = 2
    · subst h2; simp [nodeLastCurs]
    · by_cases h3 : t = 3
      · subst h3; simp [nodeLastCurs, List.getD_eq_getElem?_getD]
      · by_cases h4 : t = 4
        · subst h4; simp [nodeLastCurs, List.getD_eq_getElem?_getD]
        · simp [h1, h2, h3, h4, nodeLastCurs]

/-- **One node of the pass over the word program**, input `(table, node)`. -/
def lastCursStepProgram : Program (List (LastCurs n) × WordNode ℕ ℕ) (List (LastCurs n))
    (prodBitEncoding (lastCursTabBits n) wordNodeBits) (lastCursTabBits n) :=
  let tab := projectFirst (lastCursTabBits n) wordNodeBits
  (appendFramedList (lastCursBits n)).comp (tab.fanout ((singletonFramedList (lastCursBits n)).comp
    ((nodeLastCursProgram letterP).comp (tab.fanout
      (wordNodeCodeProgram.comp (projectSecond (lastCursTabBits n) wordNodeBits))))))

include letter_run in
/-- Running the program `lastCursStepProgram letterP` on `(acc, x)` returns `lastCursStep lo acc x`. -/
theorem lastCursStepProgram_run (acc : List (LastCurs n)) (x : WordNode ℕ ℕ) :
    (lastCursStepProgram letterP).run (acc, x) = lastCursStep lo acc x := by
  simp only [lastCursStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, nodeLastCursProgram_run lo letterP letter_run, nodeLastCursCode_code,
    singletonFramedList_run, appendFramedList_run]
  rfl

/-- The uniform bound of the bits of the letters of a node. -/
abbrev lastCursBitBound (n : ℕ) : ℕ := finBitEncodingUniformBound (Fintype.card (LastCurs n))

/-- The constant of the prefix bound of the pass over the word program. -/
def lastCursConstant (n : ℕ) : ℕ := 2 * (lastCursBitBound n + 2) + 2

include letter_run in
/-- The intermediate states of the last current fold are bounded by a monomial in the input size. -/
theorem lastCurs_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (lastCursTabBits n) wordNodeBits (lastCursStepProgram letterP).run
      (monomialMajorant (lastCursConstant n) 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (lastCursTabBits n) wordNodeBits).size (acc, entries) =
      2 * (lastCursTabBits n).size acc + 1 + (listBitEncoding wordNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (lastCursTabBits n) wordNodeBits).size (acc, entries) = m at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (lastCursStepProgram letterP).run acc consumed =
      consumed.foldl (lastCursStep lo) acc := by
    simp only [TM2ThreadedListFold.stateAfter, lastCursStepProgram_run lo letterP letter_run]
  rw [run]
  have hlen : ∀ (xs : List (WordNode ℕ ℕ)) (a : List (LastCurs n)),
      (xs.foldl (lastCursStep lo) a).length = a.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp [lastCursStep]; omega
  have hsz := listBitEncoding_size_le (lastCursBits n) (consumed.foldl (lastCursStep lo) acc) (lastCursBitBound n)
    (fun p _ => finTypeBits_size_le (LastCurs n) p)
  rw [hlen] at hsz
  have l1 : acc.length ≤ (lastCursTabBits n).size acc := length_le_listBitEncodingSize (lastCursBits n) acc
  have l2 : entries.length ≤ (listBitEncoding wordNodeBits).size entries :=
    length_le_listBitEncodingSize wordNodeBits entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hl : acc.length + consumed.length ≤ m := by omega
  have k1 : (acc.length + consumed.length) * (lastCursBitBound n + 1) ≤ m * (lastCursBitBound n + 2) :=
    Nat.mul_le_mul hl (by omega)
  rw [monomialMajorant_eval, pow_one]
  unfold lastCursConstant
  nlinarith

/-- **The table of the letters of the last currents of a word program**, by one pass. -/
def lastCursTableProgram : Program WordProgram (List (LastCurs n)) (listBitEncoding wordNodeBits) (lastCursTabBits n) :=
  (threadedListFold (lastCursTabBits n) wordNodeBits (lastCursStepProgram letterP) (lastCursConstant n) 1
    (lastCurs_prefixBound lo letterP letter_run)).comp
    ((constant _ (lastCursTabBits n) []).fanout (Program.identity _))

/-- Running the program `lastCursTableProgram lo letterP letter_run` on `ws` returns `lastCursTable
lo ws`. -/
theorem lastCursTableProgram_run (ws : WordProgram) :
    (lastCursTableProgram lo letterP letter_run).run ws = lastCursTable lo ws := by
  simp only [lastCursTableProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [lastCursStepProgram_run lo letterP letter_run]
  rfl

end EndsProgram

/-! ## The test -/

section Test

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  {E : Type} (eE : BitEncoding E) (eH : BitEncoding H) (nb nP : ℕ)
  (reachedT : H → Fin nb → Prop) (okT : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin nb → Fin nP → Prop)
  (xP : Program (E × ℕ) (Option (Fin R₀.letters)) (prodBitEncoding eE NB)
    (optionBitEncoding (finBitEncoding R₀.letters)))

/-- The encoding of the input of the test: the environment, the frame of a token, a column, a slot and a value. -/
abbrev okvInB : BitEncoding (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) :=
  prodBitEncoding eE (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding eH eH)))
    (prodBitEncoding NB (prodBitEncoding NB NB)))

open Classical in
/-- **The values of the test at a right lift and a letter**, slot by slot, column by column and value by value: the
column reached at the lift, and the read table at the letter typed at the lift moved back by its permutation with a
ledger value; nothing at no letter. -/
def okvTable : H × Option (Fin R₀.letters) → List (List (List Bool))
  | (_, none) => []
  | (ρ, some x) => (List.finRange (readers x)).map fun a => (List.finRange nb).map fun col =>
      (List.finRange nP).map fun b => decide (reachedT ρ col ∧
        okT ⟨T.lo ((T.σ x)⁻¹ * ρ) x, finCongr (hreaders _ _).symm a⟩ col b)

/-- **The test of the read table at a transport**, as a program: the letter of the last current of the source port
word of the node at the token of the frame (`xP`), and the right lift of the frame, read in the finite table of the
test at the slot, the column and the value. -/
def okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInB eE eH) BB :=
  let eP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) E (okvInB eE eH) eE := projectFirst _ _
  let fr := (projectFirst _ _).comp (projectSecond eE _)
  let kv := (projectSecond _ _).comp (projectSecond eE _)
  let tP := (projectFirst NB _).comp fr
  let ρP := (projectFirst eH eH).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let colP := (projectFirst NB _).comp kv
  let aP := (projectFirst NB NB).comp ((projectSecond NB _).comp kv)
  let bP := (projectSecond NB NB).comp ((projectSecond NB _).comp kv)
  let tab := (ofFiniteDomain (prodBitEncoding eH (optionBitEncoding (finBitEncoding R₀.letters)))
    (listBitEncoding (listBitEncoding (listBitEncoding BB))) (okvTable T readers hreaders nb nP reachedT okT)).comp
      (ρP.fanout (xP.comp (eP.fanout tP)))
  getDP bP (getDP colP (getDP aP tab []) []) false

/-- The entry of a list over the numbers below `m` at a number: its value there below `m`, the default above. -/
theorem getD_map_finRange {α : Type} (m : ℕ) (f : Fin m → α) (i : ℕ) (d : α) :
    ((List.finRange m).map f).getD i d = if h : i < m then f ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

open Classical in
/-- **The test of the read table at the frame of a transport** (Lemma 14.36): at a token whose last current has the
letter `x`, the test passes exactly when the column and the value are in range, the column is reached at the right
lift, and the slot is a slot of `x` at which the read table, typed at the right lift moved back by the permutation of
`x`, has a ledger value at the column and the value. -/
theorem okvP_run (e : E) (t off : ℕ) (ρ h : H) (col a b : ℕ) {x : Fin R₀.letters} (hx : xP.run (e, t) = some x) :
    (okvProgram T readers hreaders eE eH nb nP reachedT okT xP).run (e, ((t, off, ρ, h), (col, a, b))) =
      decide (∃ (hc : col < nb) (hb : b < nP), reachedT ρ ⟨col, hc⟩ ∧ ∃ ha : a < readers x,
        okT ⟨T.lo ((T.σ x)⁻¹ * ρ) x, finCongr (hreaders _ _).symm ⟨a, ha⟩⟩ ⟨col, hc⟩ ⟨b, hb⟩) := by
  simp only [okvProgram, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, hx, okvTable, getD_map_finRange]
  by_cases ha : a < readers x <;> by_cases hc : col < nb <;> by_cases hb : b < nP <;> simp [ha, hc, hb]

end Test

/-! ## At the environment of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ} {B : Type} (eB : BitEncoding B)
  (lo : (ℕ × Bool) → Fin R₀.letters) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (lo x).val)

variable (R₀ d B) in
/-- The environment of an entry: the expression, the program and the tuple, and a base. -/
abbrev EnvE := ((CExpr R₀.signature × DecoProgram) × List (Fin d)) × B

/-- Its encoding. -/
abbrev envEBits : BitEncoding (EnvE R₀ d B) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding compressBits decoProgramBits)
    (listBitEncoding (finBitEncoding d))) eB

/-- The default token. -/
abbrev noTok : CToken := (0, 0, (0, false), (0, false))

/-- **The letter of the last current of the source port of the node at a token of the expression of the
environment**, read off the tokens and the pass over the erased program, as a program. -/
def routeEndProgram : Program (EnvE R₀ d B × ℕ) (Option (Fin R₀.letters)) (prodBitEncoding (envEBits eB) NB)
    (optionBitEncoding (finBitEncoding R₀.letters)) :=
  let I := prodBitEncoding (envEBits eB) NB
  let cP : Program _ (CExpr R₀.signature) I compressBits :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ NB)))
  let PP : Program _ DecoProgram I decoProgramBits :=
    (projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ NB)))
  let tok : Program _ CToken I ctokenBits := getDP (projectSecond _ NB) ((tokensP (R := R₀)).comp cP) noTok
  let port : Program _ (ℕ × Bool) I PB := (projectFirst PB PB).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp tok))
  let tab : Program _ (List (LastCurs R₀.letters)) I (lastCursTabBits R₀.letters) :=
    (lastCursTableProgram lo letterP letter_run).comp (eraseProgram.comp PP)
  let idx : Program _ ℕ I NB := (projectFirst NB BB).comp port
  let ent : Program _ (LastCurs R₀.letters) I (lastCursBits R₀.letters) :=
    (selectFramedListGetD (lastCursBits R₀.letters) (none, none)).comp (idx.fanout tab)
  let pick (f : LastCurs R₀.letters → Option (Fin R₀.letters)) : Program _ (Option (Fin R₀.letters)) I
      (optionBitEncoding (finBitEncoding R₀.letters)) :=
    (ofFiniteDomain (lastCursBits R₀.letters) (optionBitEncoding (finBitEncoding R₀.letters)) f).comp ent
  ifProgram ((projectSecond NB BB).comp port) (pick Prod.snd) (pick Prod.fst)

/-- Running the program `routeEndProgram eB lo letterP letter_run` on `(e, t)` returns the value of
`portLastCur` given in the statement. -/
theorem routeEndProgram_run (e : EnvE R₀ d B) (t : ℕ) :
    (routeEndProgram eB lo letterP letter_run).run (e, t) =
      portLastCur (lastCursTable lo (eraseDecorated e.1.1.2)) (e.1.1.1.tokens.getD t noTok).2.2.1 := by
  simp only [routeEndProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, tokensP_run, eraseProgram_run, lastCursTableProgram_run, selectFramedListGetD_run, ofFiniteDomain_run,
    portLastCur]
  split_ifs <;> simp [List.getD_eq_getElem?_getD]

/-- **At a transport node the letter read is that of the last current of its source port word**: at a token of the
expression whose node is the table `(l, p, q)` and whose source port word is `Y₀` followed by the current `N₀`. -/
theorem routeEndProgram_run_of {e : EnvE R₀ d B} {t : ℕ} {l : ℕ} {p q : ℕ × Bool}
    (ht : e.1.1.1.tokens.getD t noTok = (2, l, p, q)) {Y₀ : Word} {N₀ : ℕ}
    (hw : portWordAt (eraseDecorated e.1.1.2) p = Y₀ ++ [(N₀, false)]) :
    (routeEndProgram eB lo letterP letter_run).run (e, t) = some (lo (N₀, false)) := by
  rw [routeEndProgram_run, ht]
  exact portLastCur_of_eq lo _ p hw

end Route

end SymPlGH.Record.Direct
