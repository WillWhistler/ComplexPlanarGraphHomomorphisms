module

public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The shape of the expressions for their targets (proof of Lemma 14.23, Section 14.10)

`ExprsTgtShape`: no bent map; every transport is read as a side of the map of a rotated form; every application
applies a node of the list that is no transport. `MoveSpecTgtShape kind op`: at a record of the run whose expressions
have this shape, where the configuration of the move applies, the record that the move produces has it too.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The transports that a node reads: the two transports of the map of a rotated form. -/
def ENode.sideRefs : ENode → List ℕ
  | .rotMap tR tL _ _ => [tR, tL]
  | _ => []

/-- The arguments of a node other than the transports of a rotated form. -/
def ENode.bodyRefs : ENode → List ℕ
  | .rotMap _ _ j _ => [j]
  | .juxt a b => [a, b]
  | .mtensor a b => [a, b]
  | .mcomp a b => [a, b]
  | .apply _ a => [a]
  | .placeCup _ a _ => [a]
  | .rotate a _ => [a]
  | .close a _ _ => [a]
  | .scalar _ a => [a]
  | .bend a _ => [a]
  | _ => []

/-- A transport of a displacement wire. -/
def ENode.isTransport : ENode → Bool
  | .transport _ _ _ => true
  | _ => false

/-- **The shape of the expressions for their targets**: no bent map; every transport is read as a side of the map
of a rotated form; and every application applies a node of the list that is no transport. -/
structure ExprsTgtShape (es : List ENode) : Prop where
  noBend : ∀ a k, ENode.bend a k ∉ es
  transports : ∀ i e, es[i]? = some e → e.isTransport = true → i ∈ es.flatMap ENode.sideRefs
  applies : ∀ m a, ENode.apply m a ∈ es → ∃ e, es[m]? = some e ∧ e.isTransport = false

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the shape of the expressions for their targets**: at a record of the run whose expressions have
the shape for their targets, where the configuration of the move applies, so does the record that the move
produces. -/
def MoveSpecTgtShape (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    ExprsTgtShape r.exprs → ∀ r', op r d = some r' → ExprsTgtShape r'.exprs

end Specs

end SymPlGH.Paper.Section14Record
