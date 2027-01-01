module

public import SymPlGH.Paper.Section14RecordPlusDecoRunFlat
public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns

/-!
# The decorated program of the expansion `D⁺` as a program (Section 14.10, Lemma 14.47)

The decorated program of the expansion of a closed record (`Record.plusDecoProgram`) is the decorated program of the
strings (`decoFlatP`) followed by the nodes of the program of the expansion after the program of the strings, without
labels: the empty word, the leaves of the letters of the datum, the duals and the concatenations with the colour
letters and with the letters of the datum (`plusTailP`). These depend on the program of the strings through the
number of its nodes only.

* `plusTailP`, `plusTailP_run`: the nodes after the program of the strings;
* `plusDecoP`, `plusDecoP_run`: the decorated program of the expansion of a record, from a program of the labels of
  the letters of the spellings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record (EvenProg.consP EvenProg.consP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run)

/-! ## The nodes after the program of the strings -/

section Tail

variable {P : PlusData} (Cat : PlusCatalogue P) {I : Type} {eI : BitEncoding I}
  (n0P : Program I ℕ eI NB) (rgP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The context of a concatenation: the reading of the port and the offset of the letter, the node, the input. -/
abbrev CX (I : Type) : Type := (Bool × ℕ) × (ℕ × I)

/-- The encoding of the context of a concatenation. -/
abbrev CXB (eI : BitEncoding I) : BitEncoding (CX I) := prodBitEncoding (prodBitEncoding BB NB) (prodBitEncoding NB eI)

/-- The address of the port in the context of a concatenation. -/
abbrev cPort : Program (CX I) ℕ (CXB eI) NB :=
  ifProgram ((projectFirst BB NB).comp (entProgram _))
    (addP (addP (inProgram (inProgram n0P)) (natProgram (1 + Cat.letters.length))) (inProgram (entProgram NB)))
    (inProgram (entProgram NB))

/-- The address of the leaf of the letter in the context of a concatenation. -/
abbrev cLeaf : Program (CX I) ℕ (CXB eI) NB := addP (inProgram (inProgram n0P)) ((projectSecond BB NB).comp (entProgram _))

/-- The readings and offsets of the concatenations with the colour letters. -/
def colourParams : List (Bool × ℕ) :=
  [false, true].flatMap fun b => [(false, false), (false, true), (true, false), (true, true)].map fun sc =>
    (b, 1 + Cat.letters.idxOf (Cat.colourLetter sc.1 sc.2))

/-- The readings and offsets of the concatenations with the letters of the datum. -/
def letterParams : List (Bool × ℕ) :=
  [false, true].flatMap fun b => Cat.letters.map fun a => (b, 1 + Cat.letters.idxOf a)

/-- The head of the nodes after the program of the strings: the empty word and the leaves of the letters. -/
def headNodes : DecoProgram := liftWords ([WordNode.empty] ++ Cat.letters.map fun a => WordNode.letter a.1 a.2)

/-- **The nodes after the program of the strings**, from the number of its nodes and the numbers below the number of
nodes before the duals. -/
def plusTailP : Program I DecoProgram eI decoProgramBits :=
  appP (constant eI decoProgramBits (headNodes Cat))
    (appP (mapWithProgram rgP (dualNP (entProgram NB)))
      (appP (flatMapWithProgram rgP (flatMapWithProgram (constant _ (listBitEncoding (prodBitEncoding BB NB)) (colourParams Cat))
          (EvenProg.consP (catNP (cLeaf n0P) (cPort Cat n0P)) (singleProgram (catNP (cPort Cat n0P) (cLeaf n0P))))))
        (flatMapWithProgram rgP (flatMapWithProgram (constant _ (listBitEncoding (prodBitEncoding BB NB)) (letterParams Cat))
          (EvenProg.consP (catNP (cPort Cat n0P) (cLeaf n0P)) (singleProgram (catNP (cLeaf n0P) (cPort Cat n0P))))))))

theorem drop_plusProgram (ws : WordProgram) :
    (Cat.plusProgram ws).drop (Cat.flat ws).length =
      [WordNode.empty] ++ Cat.letters.map (fun a => WordNode.letter a.1 a.2) ++
      (List.range (Cat.n1 ws)).map WordNode.dual ++ (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++
      (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws) := by
  have h : Cat.plusProgram ws = Cat.flat ws ++
      ([WordNode.empty] ++ Cat.letters.map (fun a => WordNode.letter a.1 a.2) ++
      (List.range (Cat.n1 ws)).map WordNode.dual ++ (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++
      (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)) := by
    simp [PlusCatalogue.plusProgram, PlusCatalogue.plusProgram0, List.append_assoc]
  rw [h, List.drop_left]

theorem liftWords_append (a b : WordProgram) : liftWords (a ++ b) = liftWords a ++ liftWords b := by
  simp [liftWords]

theorem liftWords_flatMap {α : Type} (l : List α) (f : α → WordProgram) :
    liftWords (l.flatMap f) = l.flatMap fun x => liftWords (f x) := by
  simp [liftWords, List.map_flatMap]

/-- **The program prints the nodes after the program of the strings.** -/
theorem plusTailP_run (ws : WordProgram) (i : I) (hn : n0P.run i = (Cat.flat ws).length)
    (hr : rgP.run i = List.range (Cat.n1 ws)) :
    (plusTailP Cat n0P rgP).run i = liftWords ((Cat.plusProgram ws).drop (Cat.flat ws).length) := by
  rw [drop_plusProgram]
  simp only [liftWords_append, liftWords_flatMap, plusTailP, appP_run, constant_run, mapWithProgram_run, hr,
    flatMapWithProgram_run, headNodes, List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)))
  · simp [liftWords, liftWordNode]
  · simp [liftWords, liftWordNode, dualNP_run]
  · refine congrArg (fun f => List.flatMap f (List.range (Cat.n1 ws))) (funext fun q => ?_)
    simp [colourParams, PlusCatalogue.catNodes, liftWords, liftWordNode, PlusCatalogue.portNode,
      PlusCatalogue.leafAddr, PlusCatalogue.dualAddr, PlusCatalogue.n1, PlusCatalogue.n0, hn, List.flatMap_map,
      List.flatMap_assoc, Nat.add_assoc, List.map_flatMap]
  · refine congrArg (fun f => List.flatMap f (List.range (Cat.n1 ws))) (funext fun q => ?_)
    simp [letterParams, PlusCatalogue.transNodes, liftWords, liftWordNode, PlusCatalogue.portNode,
      PlusCatalogue.leafAddr, PlusCatalogue.dualAddr, PlusCatalogue.n1, PlusCatalogue.n0, hn, List.flatMap_map,
      List.flatMap_assoc, Nat.add_assoc, List.map_flatMap]

end Tail


/-! ## The decorated program of the expansion -/

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (flP : Program Letter Word PB (listBitEncoding PB)) (labR : Program ((ℕ × ℕ) × Record) ℕ (prodBitEncoding LabB recordData) NB)

/-- The program of a record. -/
abbrev recWsP : Program Record WordProgram recordData programBits := programP (Program.identity recordData)

/-- The labels `(v, 0)` of the letters of the spellings. -/
abbrev recLabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding LabB recordData) LabB :=
  labR.fanout (natProgram 0)

/-- The decorated program of the strings of a record. -/
abbrev recFlatP : Program Record DecoProgram recordData decoProgramBits := decoFlatP recWsP flP (recLabP labR)

/-- The numbers below the length of a list. -/
def positionsP {I : Type} {eI : BitEncoding I} {A : Type} {eA : BitEncoding A}
    (l : Program I (List A) eI (listBitEncoding eA)) : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram (enumProgram l) ((projectFirst NB eA).comp (entProgram _))

theorem positionsP_run {I : Type} {eI : BitEncoding I} {A : Type} {eA : BitEncoding A}
    (l : Program I (List A) eI (listBitEncoding eA)) (i : I) : (positionsP l).run i = List.range (l.run i).length := by
  apply List.ext_getElem
  · simp [positionsP]
  · intro k h1 h2
    simp [positionsP]

/-- **The decorated program of the expansion of a record**, from a program of the variables of the labels of the
letters of the spellings. -/
def plusDecoP : Program Record DecoProgram recordData decoProgramBits :=
  appP (recFlatP flP labR) (plusTailP Cat (lengthProgram (recFlatP flP labR))
    (positionsP (appP (recFlatP flP labR) (constant recordData decoProgramBits (headNodes Cat)))))

theorem length_decoFlat_flatD (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) :
    (decoFlat wl lab ws).length = (flatD wl ws).length := by
  unfold flatD eraseDecorated
  rw [List.length_mapIdx, length_decoFlat, length_decoFlat]

/-- **The decorated program of the strings reads the labels at the letters of the leaves only.** -/
theorem decoFlat_congr (lab lab' : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram)
    (h : ∀ i < ws.length, (∃ c o, ws.getD i .empty = .letter c o) → ∀ k, lab i k = lab' i k) :
    decoFlat wl lab ws = decoFlat wl lab' ws := by
  rw [decoFlat_eq, decoFlat_eq]
  congr 2
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx]
    have hk : k < ws.length := by simpa using h1
    cases hn : ws[k] with
    | letter c o =>
        have hl : ∀ j, lab k j = lab' k j :=
          h k hk ⟨c, o, by rw [List.getD_eq_getElem _ _ hk, hn]⟩
        simp only [blockD, hl]
    | empty => rfl
    | cat _ _ => rfl
    | dual _ => rfl

include flP labR in
/-- **The program prints the decorated program of the expansion** with the labels `(lab i k, 0)` at the letters of
the leaves, when the program of the labels gives `lab` there and the program of the strings is the program of the
words of the decorated program of the strings. -/
theorem plusDecoP_runG (hfl : ∀ a, flP.run a = flatLetter wl a) (r : Record) (lab : ℕ → ℕ → ℕ)
    (hlab : ∀ i < r.program.length, (∃ c o, r.program.getD i .empty = .letter c o) →
      ∀ k, labR.run ((i, k), r) = lab i k)
    (hflat : Cat.flat r.program = flatD wl r.program) :
    (plusDecoP Cat flP labR).run r = plusDeco Cat wl (fun i k => (lab i k, 0)) r.program := by
  have hws : recWsP.run r = r.program := by simp [recWsP]
  have hD : (recFlatP flP labR).run r = decoFlat wl (fun i k => (lab i k, 0)) r.program := by
    rw [recFlatP, decoFlatP_run wl recWsP flP (recLabP labR) hfl r, hws]
    apply decoFlat_congr
    intro i hi hl k
    simp [recLabP, hlab i hi hl k]
  have hn : (lengthProgram (recFlatP flP labR)).run r = (Cat.flat r.program).length := by
    rw [lengthProgram_run, hD, length_decoFlat_flatD, hflat]
  have hr : (positionsP (appP (recFlatP flP labR) (constant recordData decoProgramBits (headNodes Cat)))).run r =
      List.range (Cat.n1 r.program) := by
    rw [positionsP_run, appP_run, List.length_append]
    congr 1
    rw [← lengthProgram_run (recFlatP flP labR) r, hn]
    simp only [constant_run, headNodes, liftWords, List.length_map, List.length_append, List.length_cons,
      List.length_nil, PlusCatalogue.n1, PlusCatalogue.n0]
    omega
  unfold plusDecoP plusDeco
  rw [appP_run, hD, plusTailP_run Cat _ _ r.program r hn hr]

include flP labR in
/-- **The program prints the decorated program of the expansion of a closed record**, when the program of the
labels names the variables of the starts of the ribbons (`Record.plusLab`) and the program of the strings is the
program of the words of the decorated program of the strings. -/
theorem plusDecoP_run (hfl : ∀ a, flP.run a = flatLetter wl a)
    (r : Record) (hlab : ∀ i < r.program.length, (∃ c o, r.program.getD i .empty = .letter c o) →
      ∀ k, labR.run ((i, k), r) = (Record.plusLab Cat wl K r i k).1)
    (hflat : Cat.flat r.program = flatD wl r.program) :
    (plusDecoP Cat flP labR).run r = Record.plusDecoProgram Cat wl K r :=
  plusDecoP_runG Cat wl flP labR hfl r (fun i k => (Record.plusLab Cat wl K r i k).1) hlab hflat

end Plus

end SymPlGH.Paper.Section14Record
