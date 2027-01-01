module

public import SymPlGH.Paper.Section14RecordEntranceFormsBanks
public import SymPlGH.Paper.Section14RecordProgramEntranceSize

/-!
# The contents of the faces of `D₀` with their forms as trees (Lemma 14.21, proof of Lemma 14.23)

A content with its form is written by steps that append nodes to the expressions of a record (`boxStep`,
`cupStep`, `rotStep`, `juxtStep`, `closeStep`, `scalarStep`). Each step reads the record only through the number of
its expressions and the words of its program. So a content is a tree of steps (`FTree`) whose nodes and form are
written in closed form from the address of its first node (`FTree.emit`), with the words of the rotations given
(`FTree.run_eq`). The sector of a corner, the pair of sectors of an edge and the content of a face are such trees
(`sectorF`, `pairF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- **A content with its form as a tree of steps**: a box with the bank wires of its sides, its map label, its tag and
its legs; the cup of a string; a rotation by the first `k` letters across the string of the node `p`; a
juxtaposition; a closing; a fixed scalar times a content. -/
inductive FTree
  | box (R L : Option ℕ) (tag t : ℕ) (g : List ℕ)
  | cup (p : ℕ)
  | rot (a : FTree) (p k : ℕ)
  | juxt (a b : FTree)
  | close (a : FTree) (i p : ℕ)
  | scalar (c : ℕ) (a : FTree)

section Emit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) (wd : ℕ → Word)

/-- The nodes of a rotation, written at the address `n`. -/
def rotNodesAt (Q : Word) (n : ℕ) (f : BVForm) (p k : ℕ) : List ENode :=
  [rotSideNode ops true Q p f.right, rotSideNode ops false Q p f.left, .rotMap n (n + 1) f.map k,
    .scalar (ops.rotConst f.right f.left Q) (n + 2), .rotate f.node k]

/-- The form of a rotation written at the address `n`. -/
def rotFormAt (Q : Word) (n : ℕ) (f : BVForm) : BVForm :=
  ⟨n + 4, f.right.map (ops.rotWire true Q), f.left.map (ops.rotWire false Q), n + 3⟩

/-- The nodes of a juxtaposition written at the address `n`: the gather map, then `juxtNodes`. -/
def juxtNodesAt (n : ℕ) (f₁ f₂ : BVForm) : List ENode :=
  .fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
        (ops.gatherL f₁.right f₁.left f₂.right f₂.left))
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left) ::
    juxtNodes (n + 1) f₁ f₂ n (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)

/-- The form of a juxtaposition written at the address `n`. -/
def juxtFormAt (n : ℕ) (f₁ f₂ : BVForm) : BVForm :=
  ⟨n + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left, ops.gatherL f₁.right f₁.left f₂.right f₂.left, n + 3⟩

/-- **The nodes and the form of a content**, written from the address `base`. -/
def FTree.emit : FTree → ℕ → List ENode × BVForm
  | .box R L tag t g, base =>
    ([.fixedMap tag (bankNodes banks base₀ R L) g, .fixed t [] g], ⟨base + 1, R, L, base⟩)
  | .cup p, base => ([.cup p, .cup p], ⟨base + 1, none, none, base⟩)
  | .rot a p k, base =>
    let e := a.emit base
    (e.1 ++ rotNodesAt ops (wd p) (base + e.1.length) e.2 p k, rotFormAt ops (wd p) (base + e.1.length) e.2)
  | .juxt a b, base =>
    let ea := a.emit base
    let eb := b.emit (base + ea.1.length)
    let n := base + ea.1.length + eb.1.length
    (ea.1 ++ eb.1 ++ juxtNodesAt ops banks base₀ n ea.2 eb.2, juxtFormAt ops n ea.2 eb.2)
  | .close a i p, base =>
    let e := a.emit base
    (e.1 ++ [.close e.2.map i p, .close e.2.node i p], ⟨base + e.1.length + 1, e.2.right, e.2.left, base + e.1.length⟩)
  | .scalar c a, base =>
    let e := a.emit base
    (e.1 ++ [.scalar c e.2.map, .scalar c e.2.node], ⟨base + e.1.length + 1, e.2.right, e.2.left, base + e.1.length⟩)

/-- **A content written by its steps on a record.** -/
def FTree.run : FTree → Record → Record × BVForm
  | .box R L tag t g, r => boxStep banks base₀ R L tag t g r
  | .cup p, r => cupStep p r
  | .rot a p k, r => rotStep ops p k (a.run r)
  | .juxt a b, r => juxtStep banks base₀ ops (a.run r).2 (b.run (a.run r).1)
  | .close a i p, r => closeStep i p (a.run r)
  | .scalar c a, r => scalarStep c (a.run r)

theorem Record.pushExpr_eq_pushExprs (r : Record) (e : ENode) : r.pushExpr e = r.pushExprs [e] := rfl

/-- **The steps of a content append its nodes and give its form.** -/
theorem FTree.run_eq : ∀ (t : FTree) (r : Record),
    t.run ops banks base₀ r = (r.pushExprs (t.emit ops banks base₀ r.program.word r.exprs.length).1,
      (t.emit ops banks base₀ r.program.word r.exprs.length).2)
  | .box R L tag t g, r => rfl
  | .cup p, r => rfl
  | .rot a p k, r => by
      rw [FTree.run, FTree.run_eq a r, FTree.emit]
      simp only [rotStep, rotateNodes, rotateForm, Record.pushExprs_program, Record.pushExprs_exprs,
        List.length_append, Record.pushExprs_append, rotNodesAt, rotFormAt]
  | .juxt a b, r => by
      rw [FTree.run, FTree.run_eq a r, FTree.run_eq b, FTree.emit]
      simp only [juxtStep, Record.pushExpr_eq_pushExprs, Record.pushExprs_exprs, List.length_append,
        List.length_singleton, Record.pushExprs_append, juxtNodesAt, juxtFormAt, List.cons_append, List.nil_append,
        List.append_assoc, Nat.add_assoc, Record.pushExprs_program]
      simp only [← Record.pushExprs_append, List.append_assoc, List.singleton_append]
  | .close a i p, r => by
      rw [FTree.run, FTree.run_eq a r, FTree.emit]
      simp only [closeStep, Record.pushExprs_exprs, List.length_append, Record.pushExprs_append]
  | .scalar c a, r => by
      rw [FTree.run, FTree.run_eq a r, FTree.emit]
      simp only [scalarStep, Record.pushExprs_exprs, List.length_append, Record.pushExprs_append]

/-- The number of nodes of a content. -/
def FTree.size : FTree → ℕ
  | .box .. => 2
  | .cup _ => 2
  | .rot a _ _ => a.size + 5
  | .juxt a b => a.size + b.size + 5
  | .close a _ _ => a.size + 2
  | .scalar _ a => a.size + 2

theorem FTree.length_emit : ∀ (t : FTree) (base : ℕ), (t.emit ops banks base₀ wd base).1.length = t.size
  | .box .., _ => rfl
  | .cup _, _ => rfl
  | .rot a _ _, base => by simp [FTree.emit, FTree.size, rotNodesAt, FTree.length_emit a base]
  | .juxt a b, base => by
      simp [FTree.emit, FTree.size, juxtNodesAt, juxtNodes, FTree.length_emit a base, FTree.length_emit b]; omega
  | .close a _ _, base => by simp [FTree.emit, FTree.size, FTree.length_emit a base]
  | .scalar _ a, base => by simp [FTree.emit, FTree.size, FTree.length_emit a base]

end Emit

end SymPlGH.Paper.Section14Record
