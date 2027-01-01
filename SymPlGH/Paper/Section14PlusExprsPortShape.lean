module

public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The local tensors in the ports of the expressions (Section 14.10, Lemma 14.43, (C1))

The local tensor in the port of a node (Section 14.10, Lemma 14.43) is built by a fixed tensor or map of the kit (one
local tensor), a cup, an identity, a cup placed beside an identity (no local tensor), a tensor product of two maps
(the local tensors of both), and a fixed scalar times a node (those of the node). `exprsPortLocals es i` counts the
local tensors in the port of the node `i` of the list `es`, read along the list as the parts of the nodes are (a node
that refers to itself or to a later node contributes none).

`ExprsPortShape`: the node whose local tensor in its port a construction (C1) puts in its port — the node to which a
map is applied, and the first map of a composite of two maps — has at most one local tensor in its port (Lemma 14.43,
(C1): one local tensor `Λ`, or none). `MoveSpecPortShape kind op`: at a record of the run whose expressions have this
shape, where the configuration of the move applies, the record that the move produces has it too.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The local tensors in the port of a node**, given those of the earlier nodes: one for a fixed tensor or map of the
kit, those of both for a tensor product of two maps, those of the node for a fixed scalar times a node, none
otherwise. -/
def ENode.portLocals (env : ℕ → ℕ) : ENode → ℕ
  | .fixed _ _ _ => 1
  | .fixedMap _ _ _ => 1
  | .mtensor a b => env a + env b
  | .scalar _ a => env a
  | _ => 0

/-- The local tensors in the ports of the nodes of an expression list, written after those of an earlier prefix. -/
def portLocalsFrom : List ℕ → List ENode → List ℕ
  | acc, [] => acc
  | acc, e :: rest => portLocalsFrom (acc ++ [ENode.portLocals (fun j => acc.getD j 0) e]) rest

/-- **The number of local tensors in the port of the node `i`** of an expression list. -/
def exprsPortLocals (es : List ENode) (i : ℕ) : ℕ := (portLocalsFrom [] es).getD i 0

/-- **The shape of the expressions for the local tensors in the ports of the constructions (C1)**: the node to which a
map is applied, and the first map of a composite of two maps, have at most one local tensor in their ports. -/
structure ExprsPortShape (es : List ENode) : Prop where
  applies : ∀ m a, ENode.apply m a ∈ es → exprsPortLocals es a ≤ 1
  comps : ∀ a b, ENode.mcomp a b ∈ es → exprsPortLocals es a ≤ 1

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the shape of the expressions for the local tensors in the ports**: at a record of the run whose
expressions have this shape, where the configuration of the move applies, so does the record that the move
produces. -/
def MoveSpecPortShape (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    ExprsPortShape r.exprs → ∀ r', op r d = some r' → ExprsPortShape r'.exprs

end Specs

end SymPlGH.Paper.Section14Record
