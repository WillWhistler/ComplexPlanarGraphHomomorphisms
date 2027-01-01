module

public import SymPlGH.Paper.Section14RecordProgramPieces
public import SymPlGH.Paper.Section14RecordEntrance

/-!
# Writing expression trees by machines (proof of Lemma 14.21)

An expression tree whose nodes, numbers and shape are read from an input by machines (`PTree`) is written by one
machine (`PTree.emitP`), from an address: the nodes of the tree at that address, each after the nodes it refers to, as
`ETree.emit` writes them, with the address of its root (`PTree.emitP_run`). The root of a written tree is its last node
(`ETree.emit_root`).

The juxtaposition of a list of trees (`juxtAll`) and a tree times a list of fixed scalars (`withScalars`) are written
in closed form (`juxtAll_emit`, `withScalars_emit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run subP subP_run)

/-! ## The root of a written tree -/

theorem ETree.size_pos : ∀ t : ETree, 1 ≤ t.size
  | .node _ => le_refl _
  | .rot _ _ => Nat.le_add_left _ _
  | .juxt _ _ => Nat.le_add_left _ _
  | .close _ _ _ => Nat.le_add_left _ _
  | .scalar _ _ => Nat.le_add_left _ _

/-- **The root of a written tree is its last node.** -/
theorem ETree.emit_root : ∀ (t : ETree) (base : ℕ), (t.emit base).2 = base + t.size - 1
  | .node _, base => by simp [ETree.emit, ETree.size]
  | .rot t _, base => by simp [ETree.emit, ETree.size, ETree.length_emit]
  | .juxt a b, base => by
      simp [ETree.emit, ETree.size, ETree.length_emit]; omega
  | .close t _ _, base => by simp [ETree.emit, ETree.size, ETree.length_emit]
  | .scalar _ t, base => by simp [ETree.emit, ETree.size, ETree.length_emit]

/-! ## Trees read by machines -/

/-- **An expression tree read by machines** on the input `J`: nodes, rotations, juxtapositions, closings and fixed
scalars with their numbers computed from the input, and a choice between two trees by a test of the input. -/
inductive PTree (J : Type) (eJ : BitEncoding J)
  | node (e : Program J ENode eJ enodeBits)
  | rot (t : PTree J eJ) (k : Program J ℕ eJ NB)
  | juxt (a b : PTree J eJ)
  | close (t : PTree J eJ) (i p : Program J ℕ eJ NB)
  | scalar (c : Program J ℕ eJ NB) (t : PTree J eJ)
  | ite (c : Program J Bool eJ BB) (a b : PTree J eJ)

namespace PTree

variable {J : Type} {eJ : BitEncoding J}

/-- The tree at an input. -/
def eval : PTree J eJ → J → ETree
  | .node e, j => .node (e.run j)
  | .rot t k, j => .rot (t.eval j) (k.run j)
  | .juxt a b, j => .juxt (a.eval j) (b.eval j)
  | .close t i p, j => .close (t.eval j) (i.run j) (p.run j)
  | .scalar c t, j => .scalar (c.run j) (t.eval j)
  | .ite c a b, j => if c.run j then a.eval j else b.eval j

/-- The input of the writer: the input and the address. -/
abbrev inBits (eJ : BitEncoding J) : BitEncoding (J × ℕ) := prodBitEncoding eJ NB

/-- The output of the writer: the nodes and the address of the root. -/
abbrev outBits : BitEncoding (List ENode × ℕ) := prodBitEncoding (listBitEncoding enodeBits) NB

/-- A machine of the input, read with the address. -/
def onJ {X : Type} {eX : BitEncoding X} (p : Program J X eJ eX) : Program (J × ℕ) X (inBits eJ) eX :=
  p.comp (projectFirst eJ NB)

/-- The address. -/
def BaseP : Program (J × ℕ) ℕ (inBits eJ) NB := projectSecond eJ NB

/-- Append one node to a written tree, with the new node as its root. -/
def appendNode (E : Program (J × ℕ) (List ENode × ℕ) (inBits eJ) outBits)
    (e : Program (J × ℕ) ENode (inBits eJ) enodeBits) : Program (J × ℕ) (List ENode × ℕ) (inBits eJ) outBits :=
  (appP ((projectFirst _ NB).comp E) (singleProgram e)).fanout (addP BaseP (lengthProgram ((projectFirst _ NB).comp E)))

/-- **The writer of a tree read by machines.** -/
def emitP : PTree J eJ → Program (J × ℕ) (List ENode × ℕ) (inBits eJ) outBits
  | .node e => (singleProgram (onJ e)).fanout BaseP
  | .rot t k =>
      let E := emitP t
      appendNode E (rotateP ((projectSecond _ NB).comp E) (onJ k))
  | .juxt a b =>
      let Ea := emitP a
      let la := lengthProgram ((projectFirst _ NB).comp Ea)
      let Eb := (emitP b).comp ((projectFirst eJ NB).fanout (addP BaseP la))
      (appP (appP ((projectFirst _ NB).comp Ea) ((projectFirst _ NB).comp Eb))
          (singleProgram (juxtP ((projectSecond _ NB).comp Ea) ((projectSecond _ NB).comp Eb)))).fanout
        (addP (addP BaseP la) (lengthProgram ((projectFirst _ NB).comp Eb)))
  | .close t i p =>
      let E := emitP t
      appendNode E (closeP ((projectSecond _ NB).comp E) (onJ i) (onJ p))
  | .scalar c t =>
      let E := emitP t
      appendNode E (scalarP (onJ c) ((projectSecond _ NB).comp E))
  | .ite c a b => ifProgram (onJ c) (emitP a) (emitP b)

/-- **The writer writes the tree.** -/
theorem emitP_run : ∀ (t : PTree J eJ) (j : J) (base : ℕ), (emitP t).run (j, base) = (t.eval j).emit base
  | .node e, j, base => by simp [emitP, eval, ETree.emit, onJ, BaseP]
  | .rot t k, j, base => by
      simp [emitP, appendNode, eval, ETree.emit, onJ, BaseP, emitP_run t j base]
  | .juxt a b, j, base => by
      simp [emitP, eval, ETree.emit, onJ, BaseP, emitP_run a j base, emitP_run b j]
  | .close t i p, j, base => by
      simp [emitP, appendNode, eval, ETree.emit, onJ, BaseP, emitP_run t j base]
  | .scalar c t, j, base => by
      simp [emitP, appendNode, eval, ETree.emit, onJ, BaseP, emitP_run t j base]
  | .ite c a b, j, base => by
      have ha := emitP_run a j base
      have hb := emitP_run b j base
      change (if (onJ c).run (j, base) = true then (emitP a).run (j, base) else (emitP b).run (j, base)) =
        (if c.run j = true then a.eval j else b.eval j).emit base
      change (if c.run j = true then (emitP a).run (j, base) else (emitP b).run (j, base)) = _
      split <;> assumption

end PTree

namespace PTree

variable {J J' : Type} {eJ : BitEncoding J} {eJ' : BitEncoding J'}

/-- A tree read through a machine from another input. -/
def comap (f : Program J' J eJ' eJ) : PTree J eJ → PTree J' eJ'
  | .node e => .node (e.comp f)
  | .rot t k => .rot (t.comap f) (k.comp f)
  | .juxt a b => .juxt (a.comap f) (b.comap f)
  | .close t i p => .close (t.comap f) (i.comp f) (p.comp f)
  | .scalar c t => .scalar (c.comp f) (t.comap f)
  | .ite c a b => .ite (c.comp f) (a.comap f) (b.comap f)

theorem eval_comap (f : Program J' J eJ' eJ) : ∀ (t : PTree J eJ) (j : J'), (t.comap f).eval j = t.eval (f.run j)
  | .node e, j => rfl
  | .rot t k, j => by simp [comap, eval, eval_comap f t j]
  | .juxt a b, j => by simp [comap, eval, eval_comap f a j, eval_comap f b j]
  | .close t i p, j => by simp [comap, eval, eval_comap f t j]
  | .scalar c t, j => by simp [comap, eval, eval_comap f t j]
  | .ite c a b, j => by simp [comap, eval, eval_comap f a j, eval_comap f b j]

end PTree

/-! ## Chains of juxtapositions and fixed scalars -/

/-- The trees `us` juxtaposed one after the other to a content of `a` nodes at the address `base`. -/
def juxtChain (base : ℕ) : ℕ → List ETree → List ENode
  | _, [] => []
  | a, u :: us => (u.emit (base + a)).1 ++ [.juxt (base + a - 1) (base + a + u.size - 1)] ++
      juxtChain base (a + u.size + 1) us

theorem foldl_juxt_size : ∀ (ts : List ETree) (t : ETree),
    (ts.foldl ETree.juxt t).size = t.size + (ts.map fun u => u.size + 1).sum
  | [], t => by simp
  | u :: ts, t => by
    rw [List.foldl_cons, foldl_juxt_size ts (t.juxt u)]
    simp [ETree.size]
    ring

/-- **The nodes of a juxtaposition chain.** -/
theorem foldl_juxt_emit : ∀ (ts : List ETree) (t : ETree) (base : ℕ),
    ((ts.foldl ETree.juxt t).emit base).1 = (t.emit base).1 ++ juxtChain base t.size ts
  | [], t, base => by simp [juxtChain]
  | u :: ts, t, base => by
      rw [List.foldl_cons, foldl_juxt_emit ts (t.juxt u) base]
      simp only [ETree.emit, juxtChain, ETree.length_emit, ETree.emit_root, ETree.size, List.append_assoc]

/-- The chain in closed form: the `k`-th tree at the address after the earlier ones. -/
theorem juxtChain_eq (base : ℕ) : ∀ (us : List ETree) (a : ℕ), juxtChain base a us =
    ((List.range us.length).map fun k =>
      let ak := a + ((us.take k).map fun u => u.size + 1).sum
      let u := us.getD k (.node (.cup 0))
      (u.emit (base + ak)).1 ++ [.juxt (base + ak - 1) (base + ak + u.size - 1)]).flatten
  | [], a => by simp [juxtChain]
  | u :: us, a => by
      rw [juxtChain, juxtChain_eq base us, List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
        List.map_map]
      have hm : ((List.range us.length).map fun k =>
          let ak := a + u.size + 1 + ((us.take k).map fun u => u.size + 1).sum
          let u' := us.getD k (.node (.cup 0))
          (u'.emit (base + ak)).1 ++ [ENode.juxt (base + ak - 1) (base + ak + u'.size - 1)]) =
          (List.range us.length).map ((fun k =>
            let ak := a + (((u :: us).take k).map fun u => u.size + 1).sum
            let u' := (u :: us).getD k (.node (.cup 0))
            (u'.emit (base + ak)).1 ++ [ENode.juxt (base + ak - 1) (base + ak + u'.size - 1)]) ∘ Nat.succ) := by
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
          Nat.add_assoc]
      rw [← hm]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getD_cons_zero, List.append_assoc]

/-- **The nodes of a tree times fixed scalars.** -/
theorem withScalars_emit : ∀ (cs : List ℕ) (t : ETree) (base : ℕ),
    ((withScalars t cs).emit base).1 =
      (t.emit base).1 ++ cs.mapIdx fun i c => .scalar c (base + t.size - 1 + i)
  | [], t, base => by simp [withScalars]
  | c :: cs, t, base => by
      have h := withScalars_emit cs (.scalar c t) base
      unfold withScalars at h ⊢
      rw [List.foldl_cons, h]
      simp only [ETree.emit, ETree.length_emit, ETree.emit_root, ETree.size, List.mapIdx_cons, List.append_assoc,
        List.singleton_append, Nat.add_zero]
      have := ETree.size_pos t
      have hl : List.mapIdx (fun i c => ENode.scalar c (base + (t.size + 1) - 1 + i)) cs =
          List.mapIdx (fun i c => ENode.scalar c (base + t.size - 1 + (i + 1))) cs :=
        List.mapIdx_eq_mapIdx_iff.2 fun i _ => by congr 1; omega
      rw [hl]

end SymPlGH.Paper.Section14Record
