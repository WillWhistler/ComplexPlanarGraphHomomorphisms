module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermDescent
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoNodesProgram
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAttachRetained

/-!
# The selected letters of the nodes and of short terms

Lemma 14.37. The evaluator reads the selected letters of a term only where the term is
short: at the leaves of the expression (coupons, readers and layers of readers), at the expansions of the word nodes
of the decorated program (at most one letter), and at the letter carried by a transport. One pass over the program
gives, for every node, its selected words under the trivial member when it has at most `K` letters, and its last
selected letters (`NodeSlots`, `slotRead`, `slotsOf_getD`): a reference under a member `g` is then the selected word
of its node moved by `g` (`den_ref_moveSlot`). The selected word of a term all of whose references have at most `K`
letters is the concatenation of the selected words of its leaves (`denToks_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- A selected letter. -/
abbrev Slot (R : RecordDatum L) := Σ a : Fin R.letters, Fin (R.readerCount a)

/-! ## A reference is the selected word of its node moved by its member -/

section Moves

variable (P : DecoProgram) (D : DecoReading R)

/-- The selected word of a reference at `g` is the selected word at `1` moved by `g`. -/
theorem den_ref_moveSlot (j : ℕ) (g : R.Perms) (b : Bool) :
    DecoSel.den P D (.ref j g b) = (DecoSel.den P D (.ref j 1 b)).map (DecoSel.moveSlot g) := by
  simp only [DecoSel.den]
  rw [← selWord_move_eq, DecoReading.move_map_selOf, mul_one]

/-- Selecting decorated letters at `1` is selecting the letters at the decoration. -/
theorem map_selOf_decorate (k : ℕ) (w : DecoWord) :
    (w.map (DecoLetter.decorate k)).map (D.selOf 1) = (w.map (D.selOf 1)).map (DecoSel.moveSlot (D.decoVal k)) := by
  rw [← selWord_move_eq, DecoReading.move_map_selOf, mul_one, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, DecoReading.selOf_decorate, one_mul]

/-- Selecting the reversed duals of the decorated letters at `1` is selecting the reversed duals of
    the letters at the decoration value. -/
theorem map_selOf_dual_decorate (k : ℕ) (w : DecoWord) :
    ((w.map (DecoLetter.decorate k)).reverse.map DecoLetter.dual).map (D.selOf 1) =
      ((w.reverse.map DecoLetter.dual).map (D.selOf 1)).map (DecoSel.moveSlot (D.decoVal k)) := by
  rw [← selWord_move_eq, DecoReading.move_map_selOf, mul_one]
  simp only [List.map_reverse, List.map_map]
  congr 1

end Moves

/-! ## The slot data of the nodes -/

/-- **The slot data of a node**: its selected words under the trivial member, forward and dual, when it has at most
`K` letters, and its last selected letters under the trivial member, forward and dual. -/
abbrev NodeSlots (R : RecordDatum L) := Option (SelWord R × SelWord R) × Option (Slot R) × Option (Slot R)

section Slots

variable (K : ℕ) (D : DecoReading R)

/-- **The slot data of a decorated word.** -/
def wordSlots (w : DecoWord) : NodeSlots R :=
  (if w.length ≤ K then some (w.map (D.selOf 1), (w.reverse.map DecoLetter.dual).map (D.selOf 1)) else none,
    (w.map (D.selOf 1)).getLast?, ((w.reverse.map DecoLetter.dual).map (D.selOf 1)).getLast?)

/-- The slot data of the empty word. -/
def emptySlots : NodeSlots R := (some ([], []), none, none)

/-- The slots of the empty word are the empty slots. -/
theorem wordSlots_nil : wordSlots K D [] = emptySlots := by
  simp [wordSlots, emptySlots]

/-- **The slot data of a node from the slot data of the nodes it refers to**, the selected letters of a letter node
given. -/
def slotRead (vals : List R.Perms) (g : ℕ → NodeSlots R) (n : DecoNode) (ls : Option (Slot R × Slot R)) :
    NodeSlots R :=
  match n with
  | .empty => emptySlots
  | .letter _ =>
      match ls with
      | some (sF, sD) => (if 1 ≤ K then some ([sF], [sD]) else none, some sF, some sD)
      | none => (none, none, none)
  | .cat l r =>
      ((match (g l).1, (g r).1 with
        | some (fl, dl), some (fr, dr) => if fl.length + fr.length ≤ K then some (fl ++ fr, dr ++ dl) else none
        | _, _ => none),
        (g r).2.1.or (g l).2.1, (g l).2.2.or (g r).2.2)
  | .dual i => ((g i).1.map Prod.swap, (g i).2.2, (g i).2.1)
  | .deco k i =>
      ((g i).1.map fun p => (p.1.map (DecoSel.moveSlot (vals.getD k 1)), p.2.map (DecoSel.moveSlot (vals.getD k 1))),
        (g i).2.1.map (DecoSel.moveSlot (vals.getD k 1)), (g i).2.2.map (DecoSel.moveSlot (vals.getD k 1)))

/-- The selected letters of a letter node under the trivial member, forward and dual. -/
def letterSlots (n : DecoNode) : Option (Slot R × Slot R) :=
  match n with
  | .letter p => some (D.selOf 1 (p.1, p.2, []), D.selOf 1 (DecoLetter.dual (p.1, p.2, [])))
  | _ => none

/-- **The slot data read from the slot data of the references is the slot data of the node.** -/
theorem slotRead_read (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1) (w : ℕ → DecoWord)
    (n : DecoNode) : slotRead K vals (fun j => wordSlots K D (w j)) n (letterSlots D n) = wordSlots K D (n.read w) := by
  cases n with
  | empty => exact (wordSlots_nil K D).symm
  | letter p =>
      simp only [slotRead, letterSlots, wordSlots, DecoNode.read, List.length_singleton, List.map_cons,
        List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.getLast?_singleton]
  | cat l r =>
      simp only [slotRead, wordSlots, DecoNode.read, List.map_append, List.reverse_append, List.length_append,
        List.getLast?_append]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only
        by_cases hl : (w l).length ≤ K <;> by_cases hr : (w r).length ≤ K
        · simp [hl, hr]
        · have : ¬ ((w l).length + (w r).length ≤ K) := by omega
          simp [hl, hr, this]
        · have : ¬ ((w l).length + (w r).length ≤ K) := by omega
          simp [hl, hr, this]
        · have : ¬ ((w l).length + (w r).length ≤ K) := by omega
          simp [hl, hr, this]
      · rfl
      · rfl
  | dual i =>
      simp only [slotRead, wordSlots, DecoNode.read, List.length_map, List.length_reverse, List.map_reverse,
        List.reverse_reverse, List.map_map]
      have hd : (DecoLetter.dual ∘ DecoLetter.dual) = id := by
        funext t
        obtain ⟨⟨x, o⟩, y⟩ := t
        simp [DecoLetter.dual]
      rw [hd, Function.comp_id]
      refine Prod.ext ?_ rfl
      dsimp only
      split_ifs <;> rfl
  | deco k i =>
      simp only [slotRead, wordSlots, DecoNode.read, List.length_map, ← hvals]
      rw [map_selOf_decorate D k (w i), map_selOf_dual_decorate D k (w i)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only
        split_ifs <;> rfl
      · simp only [List.getLast?_map, Option.map_map]
      · simp only [List.getLast?_map, Option.map_map]

/-- The slot read with the selected letters of a letter node from the reading. -/
def slotReadD (vals : List R.Perms) (g : ℕ → NodeSlots R) (n : DecoNode) : NodeSlots R :=
  slotRead K vals g n (letterSlots D n)

/-- **The pass gives the slot data of every node** (the slot data of the empty word off the program). -/
theorem slotsOf_getD (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1) (P : DecoProgram) (i : ℕ) :
    (sumOf (slotReadD K D vals) emptySlots P).getD i emptySlots = wordSlots K D (P.word i) := by
  have h := sumOf_getD (wordSlots K D) (slotReadD K D vals) (fun w n => slotRead_read K D vals hvals w n) P i
  rwa [wordSlots_nil] at h

/-- One step of the pass with the selected letters of the node given with it. -/
def slotStep (vals : List R.Perms) (acc : List (NodeSlots R)) (x : DecoNode × Option (Slot R × Slot R)) :
    List (NodeSlots R) :=
  acc ++ [slotRead K vals (fun i => acc.getD i emptySlots) x.1 x.2]

/-- **The pass with the selected letters of the letter nodes given is the pass of the reading.** -/
theorem slotStep_foldl (vals : List R.Perms) :
    ∀ (xs : List (DecoNode × Option (Slot R × Slot R))), (∀ x ∈ xs, x.2 = letterSlots D x.1) →
      ∀ acc : List (NodeSlots R), xs.foldl (slotStep K vals) acc =
        (xs.map Prod.fst).foldl (sumStep (slotReadD K D vals) emptySlots) acc
  | [], _, _ => rfl
  | x :: xs, hx, acc => by
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      have e : slotStep K vals acc x = sumStep (slotReadD K D vals) emptySlots acc x.1 := by
        simp only [slotStep, sumStep, slotReadD, hx x List.mem_cons_self]
      rw [e]
      exact slotStep_foldl vals xs (fun y hy => hx y (List.mem_cons_of_mem x hy)) _

end Slots

/-! ## The selected word of a short term -/

section Den

/-- **The selected word of a token** from the slot data of the nodes: an explicit word, or the selected word of the
node of a reference moved by its member (empty when the node is long). -/
def denTok (sl : List (NodeSlots R)) (t : Tok R) : SelWord R :=
  if t.1 = 0 then t.2.1
  else if t.1 = 1 then
    match (sl.getD t.2.2.1 emptySlots).1 with
    | some p => (if t.2.2.2.2 then p.1 else p.2).map (DecoSel.moveSlot t.2.2.2.1)
    | none => []
  else []

/-- The selected word of a term from its tokens. -/
def denToks (sl : List (NodeSlots R)) (ts : List (Tok R)) : SelWord R := ts.flatMap (denTok sl)

/-- A term all of whose references have at most `K` letters, without the slots of the duplications of COPY. -/
def ShortRefs (P : DecoProgram) (K : ℕ) : DecoSel R R.Perms → Prop
  | .lit _ => True
  | .ref j _ _ => P.len j ≤ K
  | .cat x y => ShortRefs P K x ∧ ShortRefs P K y
  | .dupRef _ _ _ _ => False

/-- A selection without duplicated references whose length is at most `K` has short references. -/
theorem shortRefs_of_len (P : DecoProgram) (K : ℕ) :
    ∀ σ : DecoSel R R.Perms, NoDupRef σ → DecoSel.len P σ ≤ K → ShortRefs P K σ
  | .lit _, _, _ => trivial
  | .ref j _ _, _, h => h
  | .cat x y, ⟨hx, hy⟩, h => by
      simp only [DecoSel.len] at h
      exact ⟨shortRefs_of_len P K x hx (by omega), shortRefs_of_len P K y hy (by omega)⟩

variable (K : ℕ) (P : DecoProgram) (D : DecoReading R)

/-- **The selected word of a term with short references is the concatenation of the selected words of its
tokens.** -/
theorem denToks_tokens (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) :
    ∀ σ : DecoSel R R.Perms, ShortRefs P K σ → denToks sl σ.tokens = DecoSel.den P D σ
  | .lit s, _ => by
      simp [denToks, denTok, DecoSel.tokens, DecoSel.den]
  | .ref j g b, hj => by
      have hj' : (P.word j).length ≤ K := hj
      simp only [denToks, DecoSel.tokens, List.flatMap_cons, List.flatMap_nil, List.append_nil, denTok,
        show (1 : ℕ) ≠ 0 from by decide, ↓reduceIte, hsl, wordSlots, hj']
      rw [den_ref_moveSlot P D j g b]
      cases b <;> simp [DecoSel.den, decoWordAt]
  | .cat x y, ⟨hx, hy⟩ => by
      have ex := denToks_tokens sl hsl x hx
      have ey := denToks_tokens sl hsl y hy
      simp only [denToks] at ex ey ⊢
      simp only [DecoSel.tokens, List.flatMap_append, ex, ey, List.flatMap_cons, List.flatMap_nil, denTok,
        show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte, List.append_nil, DecoSel.den]

end Den

/-! ## Optional values over possibly empty types -/

section OptE

open SymPlGH.Record.Direct.CompileProg (optCase optCase_run)

variable {I A O : Type} {eI : BitEncoding I} {eA : BitEncoding A} {eO : BitEncoding O}

open Classical in
/-- **Case analysis on an optional value**, the present value passed with the input (no default value needed). -/
def optCaseE (o : Program I (Option A) eI (optionBitEncoding eA)) (s : Program (A × I) O (prodBitEncoding eA eI) eO)
    (z : Program I O eI eO) : Program I O eI eO :=
  if h : Nonempty A then optCase o (Classical.choice h) s z else z

/-- The option case program runs the program on `some` and the default on `none`. -/
theorem optCaseE_run (o : Program I (Option A) eI (optionBitEncoding eA))
    (s : Program (A × I) O (prodBitEncoding eA eI) eO) (z : Program I O eI eO) (i : I) :
    (optCaseE o s z).run i = match o.run i with
      | some a => s.run (a, i)
      | none => z.run i := by
  unfold optCaseE
  split_ifs with h
  · exact optCase_run o _ s z i
  · rcases hx : o.run i with _ | a
    · rfl
    · exact absurd ⟨a⟩ h

/-- **An optional value mapped by a program** reading the value with the input. -/
def optMapE (o : Program I (Option A) eI (optionBitEncoding eA)) (s : Program (A × I) O (prodBitEncoding eA eI) eO) :
    Program I (Option O) eI (optionBitEncoding eO) :=
  optCaseE o ((optionSome eO).comp s) (constant _ _ none)

/-- The option map program maps `some` through its program. -/
@[simp] theorem optMapE_run (o : Program I (Option A) eI (optionBitEncoding eA))
    (s : Program (A × I) O (prodBitEncoding eA eI) eO) (i : I) :
    (optMapE o s).run i = (o.run i).map fun a => s.run (a, i) := by
  unfold optMapE
  rw [optCaseE_run]
  cases o.run i <;> simp

end OptE

/-! ## The pass as a program -/

section Programs

open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Record.Direct (decoNodeBits decoNodeCode)
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The encoding of the explicit selected words. -/
abbrev swBits : BitEncoding (SelWord R) := listBitEncoding slotBits

/-- The encoding of a pair of selected words. -/
abbrev swPairBits : BitEncoding (SelWord R × SelWord R) := prodBitEncoding swBits swBits

/-- The encoding of the slot data of a node. -/
abbrev nodeSlotsBits : BitEncoding (NodeSlots R) :=
  prodBitEncoding (optionBitEncoding swPairBits) (prodBitEncoding (optionBitEncoding slotBits) (optionBitEncoding slotBits))

/-- The encoding of the selected letters of a letter node. -/
abbrev lsBits : BitEncoding (Option (Slot R × Slot R)) := optionBitEncoding (prodBitEncoding slotBits slotBits)

/-- The environment of the pass: the bound (in unary), the values of the decorations and the slot data so far. -/
abbrev SEnv (R : RecordDatum L) := ℕ × List R.Perms × List (NodeSlots R)

/-- The encoding of the environment of the pass. -/
abbrev senvBits : BitEncoding (SEnv R) :=
  prodBitEncoding unaryNatBitEncoding (prodBitEncoding (listBitEncoding permsBits) (listBitEncoding nodeSlotsBits))

/-- The input of a step of the pass: the environment, the node and its selected letters. -/
abbrev SIn (R : RecordDatum L) := SEnv R × (DecoNode × Option (Slot R × Slot R))

/-- The encoding of the input of a step of the pass. -/
abbrev sinBits : BitEncoding (SIn R) := prodBitEncoding senvBits (prodBitEncoding decoNodeBits lsBits)

/-- A list of selected letters moved by a member, as a program. -/
def mapMoveProgram : Program (R.Perms × SelWord R) (SelWord R) (prodBitEncoding permsBits swBits) swBits :=
  (mapFramedList ((moveSlotProgram (R := R)).comp (swapProduct slotBits permsBits))).comp
    ((attachRetainedToFramedList slotBits permsBits).comp (swapProduct permsBits swBits))

/-- The move program moves a selected word by `h`. -/
@[simp] theorem mapMoveProgram_run (h : R.Perms) (w : SelWord R) :
    (mapMoveProgram (R := R)).run (h, w) = w.map (DecoSel.moveSlot h) := by
  simp [mapMoveProgram, moveSlotProgram]

/-- The swap program swaps the components of a pair. -/
theorem swapProduct_run_eq {A B : Type} (ea : BitEncoding A) (eb : BitEncoding B) :
    (swapProduct ea eb).run = Prod.swap :=
  funext fun p => by cases p; simp [swapProduct_run]

/-- The selected words of a concatenation of two nodes, as a program. -/
def catBasesProgram : Program (ℕ × (Option (SelWord R × SelWord R) × Option (SelWord R × SelWord R)))
    (Option (SelWord R × SelWord R)) (prodBitEncoding NB (prodBitEncoding (optionBitEncoding swPairBits)
      (optionBitEncoding swPairBits))) (optionBitEncoding swPairBits) :=
  let I := prodBitEncoding NB (prodBitEncoding (optionBitEncoding (swPairBits (R := R))) (optionBitEncoding swPairBits))
  let I1 := prodBitEncoding (swPairBits (R := R)) I
  let I2 := prodBitEncoding (swPairBits (R := R)) I1
  let fl : Program _ (SelWord R) I2 swBits := (projectFirst swBits swBits).comp ((projectFirst _ _).comp
    (projectSecond (swPairBits (R := R)) I1))
  let dl : Program _ (SelWord R) I2 swBits := (projectSecond swBits swBits).comp ((projectFirst _ _).comp
    (projectSecond (swPairBits (R := R)) I1))
  let fr : Program _ (SelWord R) I2 swBits := (projectFirst swBits swBits).comp (projectFirst _ _)
  let dr : Program _ (SelWord R) I2 swBits := (projectSecond swBits swBits).comp (projectFirst _ _)
  let kk : Program _ ℕ I2 NB := (projectFirst NB _).comp ((projectSecond (swPairBits (R := R)) I).comp
    (projectSecond (swPairBits (R := R)) I1))
  let both : Program _ (Option (SelWord R × SelWord R)) I2 (optionBitEncoding swPairBits) :=
    ifProgram (leP (addP ((lengthFramedList slotBits).comp fl) ((lengthFramedList slotBits).comp fr)) kk)
      ((optionSome swPairBits).comp ((appP fl fr).fanout (appP dr dl))) (constant _ _ none)
  optCaseE ((projectFirst _ _).comp (projectSecond NB _))
    (optCaseE ((projectSecond _ _).comp ((projectSecond NB _).comp (projectSecond (swPairBits (R := R)) I))) both
      (constant _ _ none))
    (constant _ _ none)

/-- The concatenation program concatenates the bases when both exist and are short. -/
theorem catBasesProgram_run (K : ℕ) (x y : Option (SelWord R × SelWord R)) :
    (catBasesProgram (R := R)).run (K, (x, y)) = match x, y with
      | some (fl, dl), some (fr, dr) => if fl.length + fr.length ≤ K then some (fl ++ fr, dr ++ dl) else none
      | _, _ => none := by
  simp only [catBasesProgram, optCaseE_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rcases x with _ | ⟨fl, dl⟩
  · rfl
  · rcases y with _ | ⟨fr, dr⟩
    · rfl
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run, leP_run, addP_run,
        lengthFramedList_run, optionSome_run, Program.fanout_run, appP_run, constant_run]
      by_cases h : fl.length + fr.length ≤ K <;> simp [h]

/-- **The slot data of a node from the slot data before it, as a program.** -/
def slotReadProgram : Program (SIn R) (NodeSlots R) sinBits nodeSlotsBits :=
  let X := sinBits (R := R)
  let env : Program _ (SEnv R) X senvBits := projectFirst _ _
  let kk : Program _ ℕ X NB := unaryToBinary.comp ((projectFirst _ _).comp env)
  let vals : Program _ (List R.Perms) X (listBitEncoding permsBits) :=
    (projectFirst _ _).comp ((projectSecond unaryNatBitEncoding _).comp env)
  let acc : Program _ (List (NodeSlots R)) X (listBitEncoding nodeSlotsBits) :=
    (projectSecond (listBitEncoding permsBits) _).comp ((projectSecond unaryNatBitEncoding _).comp env)
  let node : Program _ DecoNode X decoNodeBits := (projectFirst _ _).comp (projectSecond (senvBits (R := R)) _)
  let ls : Program _ (Option (Slot R × Slot R)) X lsBits := (projectSecond _ _).comp (projectSecond (senvBits (R := R)) _)
  let code := decoCodeProgram.comp node
  let tag : Program _ ℕ X NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let gAt (j : Program _ ℕ X NB) : Program _ (NodeSlots R) X nodeSlotsBits := getDP j acc emptySlots
  let baseOf (x : Program _ (NodeSlots R) X nodeSlotsBits) : Program _ _ X (optionBitEncoding swPairBits) :=
    (projectFirst _ _).comp x
  let lastFOf (x : Program _ (NodeSlots R) X nodeSlotsBits) : Program _ _ X (optionBitEncoding slotBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp x)
  let lastDOf (x : Program _ (NodeSlots R) X nodeSlotsBits) : Program _ _ X (optionBitEncoding slotBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp x)
  let mk (b : Program _ (Option (SelWord R × SelWord R)) X (optionBitEncoding swPairBits))
      (f d : Program _ (Option (Slot R)) X (optionBitEncoding slotBits)) : Program _ (NodeSlots R) X nodeSlotsBits :=
    b.fanout (f.fanout d)
  -- a letter node
  let XL := prodBitEncoding (prodBitEncoding (slotBits (R := R)) slotBits) X
  let sF : Program _ (Slot R) XL slotBits := (projectFirst _ _).comp (projectFirst _ _)
  let sD : Program _ (Slot R) XL slotBits := (projectSecond _ _).comp (projectFirst _ _)
  let letterSome : Program _ (NodeSlots R) XL nodeSlotsBits :=
    (ifProgram (leP (constant _ NB 1) (kk.comp (projectSecond _ _)))
      ((optionSome swPairBits).comp ((singleProgram sF).fanout (singleProgram sD))) (constant _ _ none)).fanout
      (((optionSome slotBits).comp sF).fanout ((optionSome slotBits).comp sD))
  let letterB : Program _ (NodeSlots R) X nodeSlotsBits := optCaseE ls letterSome (constant _ _ (none, none, none))
  -- a concatenation
  let gl := gAt a1
  let gr := gAt a2
  let catB : Program _ (NodeSlots R) X nodeSlotsBits :=
    mk (catBasesProgram.comp (kk.fanout ((baseOf gl).fanout (baseOf gr)))) (orElseProgram (lastFOf gr) (lastFOf gl))
      (orElseProgram (lastDOf gl) (lastDOf gr))
  -- a dual
  let gi := gAt a1
  let dualB : Program _ (NodeSlots R) X nodeSlotsBits :=
    mk (optMapE (baseOf gi) ((swapProduct swBits swBits).comp (projectFirst _ _))) (lastDOf gi) (lastFOf gi)
  -- a decoration
  let gd := gAt a2
  let v : Program _ R.Perms X permsBits := getDP a1 vals 1
  let XP := prodBitEncoding (swPairBits (R := R)) X
  let XS := prodBitEncoding (slotBits (R := R)) X
  let movePair : Program _ (SelWord R × SelWord R) XP swPairBits :=
    (mapMoveProgram.comp ((v.comp (projectSecond _ _)).fanout ((projectFirst swBits swBits).comp (projectFirst _ _)))).fanout
      (mapMoveProgram.comp ((v.comp (projectSecond _ _)).fanout ((projectSecond swBits swBits).comp (projectFirst _ _))))
  let moveOne : Program _ (Slot R) XS slotBits := moveSlotProgram.comp ((v.comp (projectSecond _ _)).fanout (projectFirst _ _))
  let decoB : Program _ (NodeSlots R) X nodeSlotsBits :=
    mk (optMapE (baseOf gd) movePair) (optMapE (lastFOf gd) moveOne) (optMapE (lastDOf gd) moveOne)
  let emptyB : Program _ (NodeSlots R) X nodeSlotsBits := constant _ _ emptySlots
  ifProgram (isNatProgram tag 0) emptyB (ifProgram (isNatProgram tag 1) letterB (ifProgram (isNatProgram tag 2) catB (ifProgram (isNatProgram tag 3) dualB
    (ifProgram (isNatProgram tag 4) decoB emptyB))))

/-- The slot read program computes the slots of a node from the earlier slots. -/
theorem slotReadProgram_run (K : ℕ) (vals : List R.Perms) (acc : List (NodeSlots R)) (n : DecoNode)
    (ls : Option (Slot R × Slot R)) :
    (slotReadProgram (R := R)).run ((K, vals, acc), (n, ls)) = slotRead K vals (fun i => acc.getD i emptySlots) n ls := by
  have hk : (unaryToBinary).run K = K := unaryToBinary_run K
  cases n with
  | empty => simp [slotReadProgram, slotRead, decoNodeCode]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp only [slotReadProgram, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, slotRead]
      simp only [show (1 : ℕ) ≠ 0 from by decide, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [optCaseE_run]
      rcases ls with _ | ⟨sF, sD⟩
      · rfl
      · simp only [Program.fanout_run, ifProgram_run, leP_run, constant_run, Program.comp_run, projectFirst_run,
          projectSecond_run, optionSome_run, singleProgram_run]
        by_cases h : 1 ≤ K <;> simp [h]
  | cat l r =>
      simp only [slotReadProgram, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, slotRead, Program.fanout_run, getDP_run, catBasesProgram_run, orElseProgram_run]
      simp
  | dual i =>
      simp only [slotReadProgram, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, slotRead, Program.fanout_run, getDP_run, optMapE_run]
      simp [swapProduct_run_eq]
  | deco k i =>
      simp only [slotReadProgram, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, slotRead, Program.fanout_run, getDP_run, optMapE_run, mapMoveProgram_run]
      simp [moveSlotProgram]

/-- The empty selected word has encoding size `2`. -/
theorem swBits_nil : (swBits (R := R)).size [] = 2 := by
  simp [swBits, listBitEncoding_size, listEncodingTokenCount]

/-- The encoding size of the selected word of a token is at most that of the token. -/
theorem swBits_tok_le (t : Tok R) : (swBits (R := R)).size t.2.1 ≤ (tokBits R).size t := by
  obtain ⟨a, w, i, g, b⟩ := t
  simp only [tokBits, decoTokBits, prodBitEncoding_size]
  change (selWordBits (R := R)).size w ≤ _
  omega

/-- **One step of the pass as a program**: the slot data of the next node appended. -/
def slotStepProgram : Program (SIn R) (SEnv R) sinBits senvBits :=
  let env : Program (SIn R) (SEnv R) sinBits senvBits := projectFirst _ _
  ((projectFirst unaryNatBitEncoding _).comp env).fanout (((projectFirst _ _).comp
    ((projectSecond unaryNatBitEncoding _).comp env)).fanout (appP ((projectSecond (listBitEncoding permsBits) _).comp
      ((projectSecond unaryNatBitEncoding _).comp env)) (singleProgram slotReadProgram)))

/-- The slot step program appends the slots of one node. -/
theorem slotStepProgram_run (K : ℕ) (vals : List R.Perms) (acc : List (NodeSlots R))
    (x : DecoNode × Option (Slot R × Slot R)) :
    (slotStepProgram (R := R)).run ((K, vals, acc), x) = (K, vals, slotStep K vals acc x) := by
  obtain ⟨n, ls⟩ := x
  simp only [slotStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    singleProgram_run, slotReadProgram_run, slotStep]

/-- Folding the slot step program computes the slots of all nodes. -/
theorem slotStepProgram_foldl (K : ℕ) (vals : List R.Perms) :
    ∀ (xs : List (DecoNode × Option (Slot R × Slot R))) (acc : List (NodeSlots R)),
      xs.foldl (fun s x => (slotStepProgram (R := R)).run (s, x)) (K, vals, acc) = (K, vals, xs.foldl (slotStep K vals) acc)
  | [], _ => rfl
  | x :: xs, acc => by
      rw [List.foldl_cons, slotStepProgram_run, slotStepProgram_foldl K vals xs, List.foldl_cons]

/-- The input of the pass: the bound, the values of the decorations, and the nodes with their selected letters. -/
abbrev SQ (R : RecordDatum L) := ℕ × List R.Perms × List (DecoNode × Option (Slot R × Slot R))

/-- The encoding of the input of the pass. -/
abbrev sqBits : BitEncoding (SQ R) :=
  prodBitEncoding unaryNatBitEncoding (prodBitEncoding (listBitEncoding permsBits)
    (listBitEncoding (prodBitEncoding decoNodeBits lsBits)))

/-- The largest size of a selected letter. -/
def slotK (R : RecordDatum L) : ℕ := ∑ s : Slot R, (slotBits (R := R)).size s

/-- The encoding size of a slot is at most `slotK R`. -/
theorem slot_size_le (x : Slot R) : (slotBits (R := R)).size x ≤ slotK R :=
  finiteTypeBitEncoding_size_le_uniform (Slot R) x

/-- The constant of the cap of the pass. -/
def slotCap (R : RecordDatum L) : ℕ := 64 * (slotK R + 1)

/-- **The slot data of all nodes as a program**: a capped fold with one step per node. -/
def slotPassProgram : Program (SQ R) (List (NodeSlots R)) sqBits (listBitEncoding nodeSlotsBits) :=
  let init : Program (SQ R) (SEnv R) sqBits senvBits :=
    (projectFirst unaryNatBitEncoding _).fanout (((projectFirst _ _).comp (projectSecond unaryNatBitEncoding _)).fanout
      (constant _ (listBitEncoding nodeSlotsBits) []))
  let xs : Program (SQ R) _ sqBits (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
    (projectSecond (listBitEncoding permsBits) _).comp (projectSecond unaryNatBitEncoding _)
  ((projectSecond (listBitEncoding permsBits) _).comp (projectSecond unaryNatBitEncoding _)).comp
    ((boundedFold senvBits (prodBitEncoding decoNodeBits lsBits) slotStepProgram (0, [], []) (slotCap R) 2).comp
      (init.fanout xs))

/-- The selected words of the slot data of a node have at most `K` letters, as many dual as forward. -/
def SlotsOK (K : ℕ) (ns : NodeSlots R) : Prop := ∀ p, ns.1 = some p → p.1.length ≤ K ∧ p.2.length = p.1.length

/-- The empty slots are bounded by `K`. -/
theorem slotsOK_empty (K : ℕ) : SlotsOK K (emptySlots (R := R)) := by
  intro p hp
  simp only [emptySlots, Option.some.injEq] at hp
  subst hp
  simp

/-- Reading a node from bounded slots gives bounded slots. -/
theorem slotsOK_slotRead (K : ℕ) (vals : List R.Perms) (g : ℕ → NodeSlots R) (hg : ∀ i, SlotsOK K (g i))
    (n : DecoNode) (ls : Option (Slot R × Slot R)) : SlotsOK K (slotRead K vals g n ls) := by
  intro p hp
  cases n with
  | empty => exact slotsOK_empty K p hp
  | letter q =>
      rcases ls with _ | ⟨sF, sD⟩
      · simp [slotRead] at hp
      · simp only [slotRead] at hp
        split_ifs at hp with h1
        · simp only [Option.some.injEq] at hp
          subst hp
          simp [h1]
  | cat l r =>
      simp only [slotRead] at hp
      rcases hl : (g l).1 with _ | ⟨fl, dl⟩ <;> rcases hr : (g r).1 with _ | ⟨fr, dr⟩ <;> rw [hl, hr] at hp
      · simp at hp
      · simp at hp
      · simp at hp
      · simp only at hp
        split_ifs at hp with h
        simp only [Option.some.injEq] at hp
        subst hp
        have h1 := (hg l (fl, dl) hl).2
        have h2 := (hg r (fr, dr) hr).2
        simp only at h1 h2
        simp only [List.length_append]
        exact ⟨by omega, by omega⟩
  | dual i =>
      simp only [slotRead, Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have := hg i q hq
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨by omega, by omega⟩
  | deco k i =>
      simp only [slotRead, Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [List.length_map]
      exact hg i q hq

/-- Folding the slot reads keeps the slots bounded. -/
theorem slotsOK_foldl (K : ℕ) (vals : List R.Perms) :
    ∀ (xs : List (DecoNode × Option (Slot R × Slot R))) (acc : List (NodeSlots R)), (∀ ns ∈ acc, SlotsOK K ns) →
      ∀ ns ∈ xs.foldl (slotStep K vals) acc, SlotsOK K ns
  | [], _, h => h
  | x :: xs, acc, h => by
      rw [List.foldl_cons]
      refine slotsOK_foldl K vals xs _ fun ns hns => ?_
      simp only [slotStep, List.mem_append, List.mem_singleton] at hns
      rcases hns with hns | rfl
      · exact h ns hns
      · refine slotsOK_slotRead K vals _ (fun i => ?_) x.1 x.2
        by_cases hi : i < acc.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact h _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact slotsOK_empty K

/-- Folding the slot steps adds one entry for each node. -/
theorem length_slotStep_foldl (K : ℕ) (vals : List R.Perms) :
    ∀ (xs : List (DecoNode × Option (Slot R × Slot R))) (acc : List (NodeSlots R)),
      (xs.foldl (slotStep K vals) acc).length = acc.length + xs.length
  | [], _ => rfl
  | x :: xs, acc => by
      rw [List.foldl_cons, length_slotStep_foldl K vals xs, List.length_cons]
      simp only [slotStep, List.length_append, List.length_singleton]
      omega

/-- A selected word of length at most `K` has bounded encoding size. -/
theorem sw_size_le {w : SelWord R} {K : ℕ} (h : w.length ≤ K) :
    (swBits (R := R)).size w ≤ 2 * (K * (slotK R + 1) + 1) := by
  have := listBitEncoding_size_le (slotBits (R := R)) w (slotK R) fun x _ => slot_size_le x
  have h2 : w.length * (slotK R + 1) ≤ K * (slotK R + 1) := Nat.mul_le_mul_right _ h
  simp only [swBits]
  omega

/-- The slot data of a node with words of at most `K` letters is linear in `K`. -/
theorem nodeSlots_size_le {K : ℕ} {ns : NodeSlots R} (h : SlotsOK K ns) :
    (nodeSlotsBits (R := R)).size ns ≤ 16 * (K * (slotK R + 1) + 1) + 4 * slotK R + 16 := by
  obtain ⟨b, f, d⟩ := ns
  have hf : (optionBitEncoding (slotBits (R := R))).size f ≤ slotK R + 1 := by
    rcases f with _ | x
    · simp
    · simp only [optionBitEncoding_size_some]; have := slot_size_le x; omega
  have hd : (optionBitEncoding (slotBits (R := R))).size d ≤ slotK R + 1 := by
    rcases d with _ | x
    · simp
    · simp only [optionBitEncoding_size_some]; have := slot_size_le x; omega
  have hb : (optionBitEncoding (swPairBits (R := R))).size b ≤ 6 * (K * (slotK R + 1) + 1) + 2 := by
    rcases b with _ | ⟨w1, w2⟩
    · simp
    · obtain ⟨h1, h2⟩ := h (w1, w2) rfl
      simp only at h1 h2
      have e1 := sw_size_le h1
      have e2 := sw_size_le (show w2.length ≤ K by omega)
      simp only [optionBitEncoding_size_some, swPairBits, prodBitEncoding_size]
      omega
  simp only [nodeSlotsBits, prodBitEncoding_size]
  omega

/-- The arithmetic of the cap of the pass. -/
theorem slotCap_arith {n K m sK accS kS vS : ℕ} (hK : K ≤ n) (hm : m ≤ n) (hkS : kS ≤ n) (hvS : vS ≤ n)
    (hacc : accS ≤ 2 * (m * (16 * (K * (sK + 1) + 1) + 4 * sK + 16 + 1) + 1)) :
    2 * kS + 1 + (2 * vS + 1 + accS) ≤ 64 * (sK + 1) * (n + 1) ^ 2 := by
  have h1 : K * (sK + 1) ≤ n * (sK + 1) := Nat.mul_le_mul_right _ hK
  have h2 : m * (16 * (K * (sK + 1) + 1) + 4 * sK + 16 + 1) ≤ n * (16 * (n * (sK + 1) + 1) + 4 * sK + 16 + 1) :=
    Nat.mul_le_mul hm (by omega)
  have e1 : n * (16 * (n * (sK + 1) + 1) + 4 * sK + 16 + 1) = 16 * (n * n * sK) + 16 * (n * n) + 4 * (n * sK) + 33 * n := by
    ring
  have e2 : 64 * (sK + 1) * (n + 1) ^ 2 = 64 * (n * n * sK) + 64 * (n * n) + 128 * (n * sK) + 128 * n + 64 * sK + 64 := by
    ring
  rw [e2]
  omega

/-- **The pass as a program is the pass** on every input. -/
theorem slotPassProgram_run (K : ℕ) (vals : List R.Perms) (xs : List (DecoNode × Option (Slot R × Slot R))) :
    (slotPassProgram (R := R)).run (K, vals, xs) = xs.foldl (slotStep K vals) [] := by
  have e1 : (slotPassProgram (R := R)).run (K, vals, xs) =
      ((boundedFold senvBits (prodBitEncoding decoNodeBits lsBits) slotStepProgram (0, [], []) (slotCap R) 2).run
        ((K, vals, []), xs)).2.2 := rfl
  rw [e1, boundedFold_run, slotStepProgram_foldl]
  intro consumed remaining hsplit
  set n := (prodBitEncoding (senvBits (R := R)) (listBitEncoding (prodBitEncoding decoNodeBits lsBits))).size
    ((K, vals, []), xs)
  have hst : stateAfter (slotStepProgram (R := R)).run (K, vals, []) consumed = (K, vals, consumed.foldl (slotStep K vals) []) :=
    slotStepProgram_foldl K vals consumed []
  rw [hst]
  have en : n = 2 * (2 * unaryNatBitEncoding.size K + 1 + (2 * (listBitEncoding (permsBits (R := R))).size vals + 1 +
      (listBitEncoding (nodeSlotsBits (R := R))).size [])) + 1 +
      (listBitEncoding (prodBitEncoding decoNodeBits (lsBits (R := R)))).size xs := by
    simp only [n, senvBits, prodBitEncoding_size]
  have hK : K ≤ n := by
    have := unaryNatBitEncoding_size K
    omega
  have hlen : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize (prodBitEncoding decoNodeBits (lsBits (R := R))) xs
    omega
  have hok := slotsOK_foldl K vals consumed [] (by simp)
  have hl := length_slotStep_foldl K vals consumed []
  generalize consumed.foldl (slotStep K vals) [] = acc at hok hl
  have hacc := listBitEncoding_size_le (nodeSlotsBits (R := R)) acc _ fun ns hns => nodeSlots_size_le (hok ns hns)
  simp only [List.length_nil, Nat.zero_add] at hl
  have hm : acc.length ≤ n := by rw [hl]; exact hlen
  simp only [senvBits, prodBitEncoding_size, slotCap]
  exact slotCap_arith (m := acc.length) hK hm (by omega) (by omega) hacc

/-! ## The selected word of a short term as a program -/

/-- **The selected word of a token** from the slot data, as a program. -/
def denTokProgram : Program (Tok R × List (NodeSlots R)) (SelWord R) (prodBitEncoding (tokBits R) (listBitEncoding nodeSlotsBits))
    swBits :=
  let X := prodBitEncoding (tokBits R) (listBitEncoding (nodeSlotsBits (R := R)))
  let t : Program _ (Tok R) X (tokBits R) := projectFirst _ _
  let sl : Program _ (List (NodeSlots R)) X (listBitEncoding nodeSlotsBits) := projectSecond _ _
  let base : Program _ (Option (SelWord R × SelWord R)) X (optionBitEncoding swPairBits) :=
    (projectFirst _ _).comp (getDP (tokNode t) sl emptySlots)
  let XP := prodBitEncoding (swPairBits (R := R)) X
  let pick : Program _ (SelWord R) XP swBits :=
    mapMoveProgram.comp (((tokMember t).comp (projectSecond _ _)).fanout
      (ifProgram ((tokOrient t).comp (projectSecond _ _)) ((projectFirst swBits swBits).comp (projectFirst _ _))
        ((projectSecond swBits swBits).comp (projectFirst _ _))))
  ifProgram (isNatProgram (tokTag t) 0) (tokSel t) (ifProgram (isNatProgram (tokTag t) 1) (optCaseE base pick (constant _ _ [])) (constant _ _ []))

/-- The token program computes the selected word of a token from the slots. -/
@[simp] theorem denTokProgram_run (t : Tok R) (sl : List (NodeSlots R)) : (denTokProgram (R := R)).run (t, sl) = denTok sl t := by
  obtain ⟨a, w, i, g, b⟩ := t
  simp only [denTokProgram, denTok, ifProgram_run, isNatProgram_run, tokTag_run, tokSel_run, Program.comp_run, projectFirst_run,
    projectSecond_run, optCaseE_run, getDP_run, tokNode_run, constant_run, mapMoveProgram_run, Program.fanout_run,
    tokMember_run, tokOrient_run]
  by_cases h0 : a = 0
  · subst h0
    simp
  · by_cases h1 : a = 1
    · subst h1
      simp only [decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, show (1 : ℕ) ≠ 0 from by decide]
      rcases (sl.getD i emptySlots).1 with _ | ⟨f, d⟩
      · rfl
      · cases b <;> rfl
    · simp [h0, h1]

/-- **The selected word of a term from its tokens, as a program**: a map over the tokens and a flattening. -/
def denToksProgram : Program (List (Tok R) × List (NodeSlots R)) (SelWord R)
    (prodBitEncoding (termBits R) (listBitEncoding nodeSlotsBits)) swBits :=
  (flattenFramedList slotBits).comp ((mapFramedList (denTokProgram (R := R))).comp
    (attachRetainedToFramedList (tokBits R) (listBitEncoding nodeSlotsBits)))

/-- The tokens program computes the selected word of a list of tokens from the slots. -/
@[simp] theorem denToksProgram_run (ts : List (Tok R)) (sl : List (NodeSlots R)) :
    (denToksProgram (R := R)).run (ts, sl) = denToks sl ts := by
  simp [denToksProgram, denToks, List.flatMap, Function.comp_def]

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
