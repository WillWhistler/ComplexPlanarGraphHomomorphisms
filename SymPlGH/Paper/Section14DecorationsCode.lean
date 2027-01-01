module

public import SymPlGH.Paper.Section14DecorationsProgramRun
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Sqrt

/-!
# The sequence of Lemma 14.47 on the code of the diagram (Section 14.10)

The diagram of Lemma 14.47 is written as lists of tuples of numbers (`RibbonDiagram.code`): a node as its kind and its
children, a piece as its kind, its occurrence or its slot and its direction, a factor as its kind, its index and its
inversion. `slpC` reads the sequence of the multiplications off the code by maps over index ranges, look-ups and
comparisons only, and gives the sequence `RibbonDiagram.slp` written as tuples (`slpC_code`). This is the form in
which the sequence is computed by a program.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

/-! ## Codes -/

/-- The code of a node. -/
abbrev NodeC := ℕ × ℕ × ℕ
/-- The code of a piece. -/
abbrev SegC := ℕ × ℕ × ℕ × Bool
/-- The code of a factor. -/
abbrev AtomC := ℕ × ℕ × Bool
/-- The code of a diagram. -/
abbrev DCode := List NodeC × List (List SegC) × List (List (List AtomC)) × List (List AtomC) × List Bool ×
  List (List AtomC)
/-- The code of an instruction. -/
abbrev InstrC := Reg × Reg × Bool × Reg × Bool

/-- The code of a node: its kind and its children. -/
def PNode.code : PNode → NodeC
  | .empty => (0, 0, 0)
  | .leaf => (1, 0, 0)
  | .cat a b => (2, a, b)
  | .dual a => (3, a, 0)

/-- The code of a piece. -/
def PathSeg.code : PathSeg → SegC
  | .own o => (0, o, 0, false)
  | .portion P c rv => (1, P, c, rv)

/-- The code of a factor. -/
def atomCode : Atom × Bool → AtomC
  | (.leaf ℓ, i) => (0, ℓ, i)
  | (.disc d, i) => (1, d, i)

/-- **The code of a diagram.** -/
def RibbonDiagram.code (D : RibbonDiagram) : DCode :=
  (D.nodes.map PNode.code, D.desc.map (·.map PathSeg.code), D.trans.map (·.map (·.map atomCode)),
    D.discs.map (·.map atomCode), D.startEnd, D.startTr.map (·.map atomCode))

/-- The code of an instruction. -/
def Instr.code (i : Instr) : InstrC := (i.dst, i.a, i.ia, i.b, i.ib)

/-- The code of a key of a piece. -/
def keyCode : ℕ ⊕ (ℕ × ℕ) → ℕ
  | .inl o => Nat.pair 0 o
  | .inr (P, c) => Nat.pair 1 (Nat.pair P c)

theorem keyCode_inj : Function.Injective keyCode := by
  intro a b h
  rcases a with o | ⟨P, c⟩ <;> rcases b with o' | ⟨P', c'⟩ <;> simp_all [keyCode, Nat.pair_eq_pair]

/-- The key of the code of a piece. -/
def segKeyC (s : SegC) : ℕ := if s.1 = 1 then Nat.pair 1 (Nat.pair s.2.1 s.2.2.1) else Nat.pair 0 s.2.1

theorem segKeyC_code (s : PathSeg) : segKeyC s.code = keyCode (RibbonDiagram.key s) := by
  cases s <;> simp [segKeyC, PathSeg.code, keyCode, RibbonDiagram.key]

/-! ## The sequence on the code -/

section C

variable (c : DCode)

/-- The nodes. -/
def nodesL : List NodeC := c.1
/-- The pieces. -/
def descL : List (List SegC) := c.2.1
/-- The transitions. -/
def transL : List (List (List AtomC)) := c.2.2.1
/-- The discs. -/
def discsL : List (List AtomC) := c.2.2.2.1
/-- The ends of the starts. -/
def seL : List Bool := c.2.2.2.2.1
/-- The transitions from the starts. -/
def stL : List (List AtomC) := c.2.2.2.2.2

/-- A product of factors on codes. -/
def prodInstrC (t a b : ℕ) (ar : AtomC → Reg) (l : List AtomC) : List InstrC :=
  ((t, a, b, 0), oneR, false, oneR, false) :: (List.range l.length).map fun j =>
    ((t, a, b, j + 1), (t, a, b, j), false, ar (l.getD j (0, 0, false)), (l.getD j (0, 0, false)).2.2)

/-- The register of a factor of a disc. -/
def discArC (d : ℕ) (x : AtomC) : Reg :=
  if x.1 = 0 then (0, x.2.1, 0, 0) else
    if x.2.1 < d then (1, x.2.1, 0, ((discsL c).getD x.2.1 []).length) else oneR

/-- The register of a factor of a transition. -/
def arC (x : AtomC) : Reg := if x.1 = 0 then (0, x.2.1, 0, 0) else (1, x.2.1, 0, ((discsL c).getD x.2.1 []).length)

/-- The pieces of a node. -/
def descC (Y : ℕ) : List SegC := (descL c).getD Y []

/-- The factors of a transition. -/
def transC (Y k : ℕ) : List AtomC := ((transL c).getD Y []).getD k []

/-- The lists of the discs. -/
def discCodeC : List InstrC :=
  (List.range (discsL c).length).flatMap fun d => prodInstrC 1 d 0 (discArC c d) ((discsL c).getD d [])

/-- The transitions. -/
def transCodeC : List InstrC :=
  (List.range (nodesL c).length).flatMap fun Y =>
    (List.range (descC c Y).length).flatMap (fun k => prodInstrC 2 Y k (arC c) (transC c Y k)) ++
      prodInstrC 3 Y 0 (arC c) ((stL c).getD Y [])

/-- One piece. -/
def segC (Y k : ℕ) : List InstrC :=
  let s := (descC c Y).getD k (0, 0, 0, false)
  let g : Reg := if s.1 = 1 then (if Y < s.2.1 ∧ s.2.1 < (nodesL c).length then (6, s.2.1, 0, 0) else oneR) else oneR
  let rv : Bool := decide (s.1 = 1) && s.2.2.2
  [((5, Y, k, 0), g, rv, (4, Y, k, 0), false),
    ((4, Y, k + 1, 0), (2, Y, k, (transC c Y k).length), false, (5, Y, k, 0), false),
    ((7, Y, k, 0), (if rv then g else oneR), rv, (4, Y, k, 0), false)]

/-- One node. -/
def nodeC (Y : ℕ) : List InstrC :=
  ((4, Y, 0, 0), oneR, false, oneR, false) :: ((List.range (descC c Y).length).flatMap (segC c Y) ++
    [((6, Y, 0, 0), (if (descC c Y).length = 0 then oneR else (5, Y, (descC c Y).length - 1, 0)), false, oneR,
      false)])

/-- The nodes. -/
def nodesCodeC : List InstrC := (List.range (nodesL c).length).reverse.flatMap (nodeC c)

/-- The child at a slot. -/
def slotC (Y cc : ℕ) : Option ℕ :=
  let t := (nodesL c).getD Y (0, 0, 0)
  if t.1 = 2 ∧ cc = 0 ∧ t.2.1 < Y then some t.2.1 else
  if t.1 = 2 ∧ cc = 1 ∧ t.2.2 < Y then some t.2.2 else
  if t.1 = 3 ∧ cc = 0 ∧ t.2.1 < Y then some t.2.1 else none

/-- The bijection of a slot. -/
def bC (Y cc : ℕ) : List InstrC :=
  match slotC c Y cc with
  | none => []
  | some ch => [((8, Y, cc, 0), (if (descC c Y).length = 0 then oneR else
      if ((descC c ch).map segKeyC).idxOf (Nat.pair 1 (Nat.pair Y cc)) < (descC c ch).length then
        (7, ch, ((descC c ch).map segKeyC).idxOf (Nat.pair 1 (Nat.pair Y cc)), 0) else oneR), false, oneR, false)]

/-- The bijection of a leaf of the program. -/
def leafC (Y : ℕ) : List InstrC :=
  if ((nodesL c).getD Y (0, 0, 0)).1 = 1 then
    [if (descC c Y).length = 0 then ((9, Y, 0, 0), oneR, false, oneR, false)
     else if (seL c).getD Y false then ((9, Y, 0, 0), (6, Y, 0, 0), true, (3, Y, 0, ((stL c).getD Y []).length), false)
     else ((9, Y, 0, 0), oneR, false, (3, Y, 0, ((stL c).getD Y []).length), false)]
  else []

/-- The bijections of the slots and of the leaves. -/
def finalCodeC : List InstrC := (List.range (nodesL c).length).flatMap fun Y => bC c Y 0 ++ bC c Y 1 ++ leafC c Y

/-- **The sequence of the multiplications on the code of a diagram.** -/
def slpC : List InstrC := discCodeC c ++ transCodeC c ++ nodesCodeC c ++ finalCodeC c

end C

/-! ## The sequence on the code is the sequence -/

namespace RibbonDiagram

variable (D : RibbonDiagram)

theorem getD_map_nil_code {α β : Type*} (l : List (List α)) (f : α → β) (i : ℕ) :
    (l.map (·.map f)).getD i [] = (l.getD i []).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem nodesL_code : nodesL D.code = D.nodes.map PNode.code := rfl

theorem descC_code (Y : ℕ) : descC D.code Y = (D.descOf Y).map PathSeg.code := getD_map_nil_code _ _ _

theorem discs_code (d : ℕ) : (discsL D.code).getD d [] = (D.discOf d).map atomCode := getD_map_nil_code _ _ _

theorem stL_code (Y : ℕ) : (stL D.code).getD Y [] = (D.startTrOf Y).map atomCode := getD_map_nil_code _ _ _

theorem transC_code (Y k : ℕ) : transC D.code Y k = (D.transOf Y k).map atomCode := by
  unfold transC transL RibbonDiagram.code
  simp only
  rw [show ((D.trans.map (·.map (·.map atomCode))).getD Y []) = (D.trans.getD Y []).map (·.map atomCode) from
    getD_map_nil_code _ _ _]
  exact getD_map_nil_code _ _ _

theorem prodTail_code (t a b : ℕ) (ar : Atom → Reg) : ∀ (j : ℕ) (l : List (Atom × Bool)),
    (prodTail t a b ar j l).map Instr.code = (List.range l.length).map fun i =>
      ((t, a, b, j + i + 1), (t, a, b, j + i), false, ar (l.getD i (.leaf 0, false)).1, (l.getD i (.leaf 0, false)).2)
  | _, [] => rfl
  | j, x :: l => by
    rw [prodTail, List.map_cons, prodTail_code t a b ar (j + 1) l, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp [Instr.code]) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, List.getD_cons_succ]
    rw [show j + 1 + i + 1 = j + (i + 1) + 1 by omega, show j + 1 + i = j + (i + 1) by omega]

theorem prodCode_code (t a b : ℕ) (ar : Atom → Reg) (arc : AtomC → Reg) (har : ∀ x, arc (atomCode x) = ar x.1)
    (l : List (Atom × Bool)) : (prodCode t a b ar l).map Instr.code = prodInstrC t a b arc (l.map atomCode) := by
  unfold prodCode prodInstrC
  rw [List.map_cons, prodTail_code]
  simp only [Instr.code, List.length_map, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i hi
  have hi' : i < l.length := List.mem_range.mp hi
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
    Option.map_some, Option.getD_some, har]
  obtain ⟨x, b'⟩ := l[i]
  cases x <;> rfl

theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_inj hf a l]
    by_cases h : b = a
    · subst h; simp
    · have : f b ≠ f a := fun e => h (hf e)
      simp [h, this]

theorem getD_code_seg (Y k : ℕ) : (descC D.code Y).getD k (0, 0, 0, false) = (D.segOf Y k).code := by
  rw [descC_code, segOf]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (D.descOf Y)[k]? <;> rfl

theorem nodes_code_getD (Y : ℕ) : (nodesL D.code).getD Y (0, 0, 0) = (D.progNode Y).code := by
  rw [nodesL_code, progNode]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases D.nodes[Y]? <;> rfl

theorem discArC_code (d : ℕ) (x : Atom × Bool) : discArC D.code d (atomCode x) = D.discAtomR d x.1 := by
  obtain ⟨a, i⟩ := x
  cases a with
  | leaf ℓ => rfl
  | disc e =>
    simp only [discArC, atomCode, discAtomR, Nat.one_ne_zero, ↓reduceIte]
    rw [discs_code, List.length_map]
    by_cases h : e < d <;> simp [h]

theorem arC_code (x : Atom × Bool) : arC D.code (atomCode x) = D.atomR x.1 := by
  obtain ⟨a, i⟩ := x
  cases a with
  | leaf ℓ => rfl
  | disc e =>
    simp only [arC, atomCode, atomR, Nat.one_ne_zero, ↓reduceIte]
    rw [discs_code, List.length_map]

theorem discCode_code : D.discCode.map Instr.code = discCodeC D.code := by
  unfold discCode discCodeC
  rw [List.map_flatMap]
  have hl : (discsL D.code).length = D.discs.length := by simp [discsL, RibbonDiagram.code]
  rw [hl]
  refine List.flatMap_congr fun d _ => ?_
  rw [prodCode_code 1 d 0 _ _ (D.discArC_code d), discs_code]

theorem transCode_code : D.transCode.map Instr.code = transCodeC D.code := by
  unfold transCode transCodeC
  rw [List.map_flatMap]
  have hl : (nodesL D.code).length = D.nNodes := by simp [nodesL, RibbonDiagram.code, nNodes]
  rw [hl]
  refine List.flatMap_congr fun Y _ => ?_
  rw [List.map_append, List.map_flatMap, descC_code, List.length_map]
  congr 1
  · refine List.flatMap_congr fun k _ => ?_
    rw [prodCode_code 2 Y k _ _ D.arC_code, transC_code]
  · rw [prodCode_code 3 Y 0 _ _ D.arC_code, stL_code]

theorem segCode_code (Y k : ℕ) : (D.segCode Y k).map Instr.code = segC D.code Y k := by
  unfold segCode segC
  rw [getD_code_seg, transC_code, List.length_map]
  have hl : (nodesL D.code).length = D.nNodes := by simp [nodesL, RibbonDiagram.code, nNodes]
  rw [hl]
  cases D.segOf Y k with
  | own o => simp [PathSeg.code, Instr.code]
  | portion P c rv => by_cases h : Y < P ∧ P < D.nNodes <;> cases rv <;> simp [PathSeg.code, Instr.code, rGR, h]

theorem nodeCode_code (Y : ℕ) : (D.nodeCode Y).map Instr.code = nodeC D.code Y := by
  unfold nodeCode nodeC
  rw [List.map_cons, List.map_append, List.map_flatMap, descC_code, List.length_map]
  congr 1
  congr 1
  exact List.flatMap_congr fun k _ => D.segCode_code Y k

theorem nodesCode_code : D.nodesCode.map Instr.code = nodesCodeC D.code := by
  unfold nodesCode nodesCodeC
  rw [List.map_flatMap]
  have hl : (nodesL D.code).length = D.nNodes := by simp [nodesL, RibbonDiagram.code, nNodes]
  rw [hl]
  exact List.flatMap_congr fun Y _ => D.nodeCode_code Y

theorem slotC_code (Y cc : ℕ) : slotC D.code Y cc = D.slotChild Y cc := by
  unfold slotC slotChild
  rw [nodes_code_getD]
  cases D.progNode Y with
  | empty => simp [PNode.code]
  | leaf => simp [PNode.code]
  | cat a b =>
    rcases cc with _ | _ | cc
    · by_cases h : a < Y <;> simp [PNode.code, h]
    · by_cases h : b < Y <;> simp [PNode.code, h]
    · simp [PNode.code]
  | dual a =>
    rcases cc with _ | cc
    · by_cases h : a < Y <;> simp [PNode.code, h]
    · simp [PNode.code]

theorem idxOf_key_code (k : ℕ ⊕ (ℕ × ℕ)) : ∀ l : List PathSeg,
    ((l.map PathSeg.code).map segKeyC).idxOf (keyCode k) = (l.map key).idxOf k
  | [] => rfl
  | s :: l => by
    simp only [List.map_cons, List.idxOf_cons, segKeyC_code, idxOf_key_code k l]
    by_cases h : key s = k
    · simp [h]
    · have : keyCode (key s) ≠ keyCode k := fun e => h (keyCode_inj e)
      simp [h, this]

theorem idx_code (ch Y cc : ℕ) :
    ((descC D.code ch).map segKeyC).idxOf (Nat.pair 1 (Nat.pair Y cc)) = D.segIdx ch (.inr (Y, cc)) := by
  unfold segIdx
  rw [descC_code]
  exact idxOf_key_code (.inr (Y, cc)) _

theorem bCode_code (Y cc : ℕ) : (D.bCode Y cc).map Instr.code = bC D.code Y cc := by
  unfold bCode bC
  rw [slotC_code]
  cases D.slotChild Y cc with
  | none => rfl
  | some ch =>
    dsimp only
    rw [idx_code]
    simp only [List.map_cons, List.map_nil, Instr.code, descC_code, List.length_map, List.length_eq_zero_iff]

theorem leafCode_code (Y : ℕ) : (D.progLeafCode Y).map Instr.code = leafC D.code Y := by
  unfold progLeafCode leafC leafInstr
  rw [nodes_code_getD, descC_code, stL_code, List.length_map, List.length_map]
  have hse : (seL D.code).getD Y false = D.startEndOf Y := rfl
  rw [hse]
  cases h : D.progNode Y with
  | leaf => simp only [PNode.code, ↓reduceIte, List.map_cons, List.map_nil, List.length_eq_zero_iff]; split_ifs <;> rfl
  | empty => simp [PNode.code]
  | cat a b => simp [PNode.code]
  | dual a => simp [PNode.code]

theorem finalCode_code : D.finalCode.map Instr.code = finalCodeC D.code := by
  unfold finalCode finalCodeC
  rw [List.map_flatMap]
  have hl : (nodesL D.code).length = D.nNodes := by simp [nodesL, RibbonDiagram.code, nNodes]
  rw [hl]
  refine List.flatMap_congr fun Y _ => ?_
  rw [List.map_append, List.map_append, D.bCode_code, D.bCode_code, D.leafCode_code]

/-- **The sequence on the code is the sequence of Lemma 14.47.** -/
theorem slpC_code : slpC D.code = D.slp.map Instr.code := by
  unfold slpC slp
  rw [List.map_append, List.map_append, List.map_append, discCode_code, transCode_code, nodesCode_code,
    finalCode_code]

end RibbonDiagram

end SymPlGH.Paper.Decorations
