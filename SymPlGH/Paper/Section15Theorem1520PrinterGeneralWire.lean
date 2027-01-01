module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralParse
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSpineWindows
public import SymPlGH.Paper.Section15Theorem1520ClustersWire

/-!
# Printed trees carried to the datum with the wire

See Section 15 (Theorem 15.20, Step 7).

A tree carried along an equality of words keeps its distributed tree and its scalar.
A property of the nodes of a tree (`PrintedTree.AllNodes`) holds at the nodes of the carried tree when it holds at the
images of the nodes, and it holds at the nodes of every tree of nodes on at most `N` letters when it holds at every
state on at most `N` letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Evaluation.Odd.Record.Bend (castExpr)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace PrintedTree

variable {n : ℕ} {S : CouponSignature n} {N : ℕ}

/-- **A property of the nodes of a printed tree**: it holds at every node expression. -/
def AllNodes (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop) : ∀ {w : List (Fin n)}, PrintedTree S N w → Prop
  | _, .node e _ => P e
  | _, .insert s e _ => P e ∧ AllNodes P s
  | _, .read s => AllNodes P s
  | _, .juxtapose s s' => AllNodes P s ∧ AllNodes P s'

/-- A property of the nodes holds at a carried tree. -/
theorem allNodes_castTree (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop) {w w' : List (Fin n)} (h : w = w')
    (p : PrintedTree S N w) (hp : AllNodes P p) : AllNodes P (castTree h p) := by
  subst h
  exact hp

/-- **Every node of a printed tree is on at most `N` letters**, so a property of all such states holds at its
nodes. -/
theorem allNodes_of_bounded (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop)
    (hP : ∀ {w : List (Fin n)} (e : Expr S [] w), w.length ≤ N → P e) :
    ∀ {w : List (Fin n)} (p : PrintedTree S N w), AllNodes P p
  | _, .node e hw => hP e hw
  | _, .insert s e hw => ⟨hP e hw, allNodes_of_bounded P hP s⟩
  | _, .read s => allNodes_of_bounded P hP s
  | _, .juxtapose s s' => ⟨allNodes_of_bounded P hP s, allNodes_of_bounded P hP s'⟩

end PrintedTree

/-! ## Trees carried along an equality of words -/

section CastParse

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {D : R.NodeDict} (enc : NodeEnc R D)
  {N : ℕ}

/-- The labels of a carried tree, read on the tree. -/
def castTreeLabels {w w' : List (Fin R.letters)} (h : w = w') (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount (PrintedTree.castTree h p).toExpr) :
    Expr.Labels R.Perms R.readerCount p.toExpr := by
  subst h
  exact ℓ

/-- A carried tree has the distributed tree of the tree. -/
theorem xtreeOf_castTree {w w' : List (Fin R.letters)} (h : w = w') (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount (PrintedTree.castTree h p).toExpr) :
    xtreeOf laws enc (PrintedTree.castTree h p) ℓ = xtreeOf laws enc p (castTreeLabels h p ℓ) := by
  subst h
  rfl

/-- A carried tree has the scalar of the tree. -/
theorem xscalar_castTree {w w' : List (Fin R.letters)} (h : w = w') (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount (PrintedTree.castTree h p).toExpr) :
    xscalar enc (PrintedTree.castTree h p) ℓ = xscalar enc p (castTreeLabels h p ℓ) := by
  subst h
  rfl

/-- **The encoder is correct at the nodes of a tree at all labels** when it is correct at every labelling of every
node. -/
theorem nodesOK_of_allNodes : ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w),
    p.AllNodes (fun e => ∀ ℓ, enc.CorrectAt laws e ℓ) → ∀ ℓ, NodesOK laws enc p ℓ
  | _, .node _ _, h, _ => h _
  | _, .insert s _ _, h, _ => ⟨h.1 _, nodesOK_of_allNodes s h.2 _⟩
  | _, .read s, h, _ => nodesOK_of_allNodes s h _
  | _, .juxtapose s s', h, _ => ⟨nodesOK_of_allNodes s h.1 _, nodesOK_of_allNodes s' h.2 _⟩

end CastParse

/-! ## Printed trees carried to the datum with the wire -/

section Wire

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters) {N : ℕ}

/-- **A property of the nodes holds at the image of a tree** when it holds at the images of the nodes. -/
theorem PrintedTree.allNodes_wembTree
    (P : ∀ {w : List (Fin (R.letters + 2))}, Expr (R.adjoinWire W).signature [] w → Prop) :
    ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w),
      p.AllNodes (fun e => P (wembExpr W e)) → (p.wembTree W).AllNodes P
  | _, .node _ _, h => h
  | _, .insert s _ _, h =>
      PrintedTree.allNodes_castTree _ _ _ ⟨h.1, PrintedTree.allNodes_castTree _ _ _ (allNodes_wembTree P s h.2)⟩
  | _, .read s, h => PrintedTree.allNodes_castTree _ _ _ (PrintedTree.allNodes_castTree _ _ _ (allNodes_wembTree P s h))
  | _, .juxtapose s s', h =>
      PrintedTree.allNodes_castTree _ _ _ ⟨allNodes_wembTree P s h.1, allNodes_wembTree P s' h.2⟩

/-- The readers keep a property of the nodes. -/
theorem PrintedTree.allNodes_readStepT {n : ℕ} {S : CouponSignature n}
    (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop) {w : List (Fin n)} (q : ℕ) (p : PrintedTree S N w)
    (h : p.AllNodes P) : (p.readStepT q).AllNodes P := by
  unfold PrintedTree.readStepT
  split_ifs with hq
  · exact PrintedTree.allNodes_castTree _ _ _ (PrintedTree.allNodes_castTree _ _ _ h)
  · exact h

/-- The readers at a list of positions keep a property of the nodes. -/
theorem PrintedTree.allNodes_readListT {n : ℕ} {S : CouponSignature n}
    (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop) {w : List (Fin n)} :
    ∀ (qs : List ℕ) (p : PrintedTree S N w), p.AllNodes P → (p.readListT qs).AllNodes P
  | [], _, h => h
  | q :: qs, p, h => allNodes_readListT P qs _ (PrintedTree.allNodes_readStepT P q p h)

/-- The readers at every position keep a property of the nodes. -/
theorem PrintedTree.allNodes_readAllT {n : ℕ} {S : CouponSignature n}
    (P : ∀ {w : List (Fin n)}, Expr S [] w → Prop) {w : List (Fin n)} (p : PrintedTree S N w)
    (h : p.AllNodes P) : p.readAllT.AllNodes P :=
  PrintedTree.allNodes_readListT P _ p h

end Wire

end SymPlGH.Paper.EntryForm
