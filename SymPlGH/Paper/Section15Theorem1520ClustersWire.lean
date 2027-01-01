module

public import SymPlGH.Paper.Section15Theorem1520ClustersReaders
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap

/-!
# The image of a tree map in the datum with the wire adjoined (Theorem 15.20)

A tree of realisable nodes of the datum is carried to one of the datum with the wire adjoined, node by node
(`PrintedTree.wembTree`): its map is the image of the map (`PrintedTree.toExpr_wembTree`) and its clusters are the
clusters (`PrintedTree.clusters_wembTree`). So the image of a tree map factors through the hull of every nonempty
cluster at every labelling (`hullFactAny_wembExpr_treeExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Evaluation.Odd.Record.Bend
open SymPlGH.Evaluation.Odd.Record.HullProduct
open PlanarCounting.Statement (ExactFieldPresentation)

namespace PrintedTree

variable {n : ℕ} {S : CouponSignature n} {N : ℕ}

/-- A tree on a word as a tree on an equal word. -/
def castTree {w w' : List (Fin n)} (h : w = w') (t : PrintedTree S N w) : PrintedTree S N w' := h ▸ t

theorem toExpr_castTree {w w' : List (Fin n)} (h : w = w') (t : PrintedTree S N w) :
    (castTree h t).toExpr = castExpr rfl h t.toExpr := by
  subst h
  rfl

theorem clusters_castTree {w w' : List (Fin n)} (h : w = w') (t : PrintedTree S N w) :
    (castTree h t).clusters = t.clusters := by
  subst h
  rfl

end PrintedTree

section Wire

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters) {N : ℕ}

/-- **The image of a tree of realisable nodes** in the datum with the wire adjoined, node by node. -/
def PrintedTree.wembTree : ∀ {w : List (Fin R.letters)}, PrintedTree R.signature N w →
    PrintedTree (R.adjoinWire W).signature N (w.map wemb)
  | _, .node (w := w) e hw => .node (wembExpr W e) (by simpa using hw)
  | _, .insert (l := l) (r := r) (w := w) s e hw =>
      PrintedTree.castTree (by simp)
        (.insert (PrintedTree.castTree (by simp : (l ++ [] ++ r).map wemb = l.map wemb ++ [] ++ r.map wemb)
          s.wembTree) (wembExpr W e) (by simpa using hw))
  | _, .read (l := l) (r := r) (a := a) s =>
      PrintedTree.castTree (by simp)
        (.read (PrintedTree.castTree (by simp : (l ++ [a] ++ r).map wemb = l.map wemb ++ [wemb a] ++ r.map wemb)
          s.wembTree))
  | _, .juxtapose (w := w) (w' := w') s s' =>
      PrintedTree.castTree (List.map_append ..).symm (.juxtapose s.wembTree s'.wembTree)

/-- The skeleton of the map of the image is the image of the skeleton. -/
theorem PrintedTree.skel_wembTree : ∀ {w : List (Fin R.letters)} (t : PrintedTree R.signature N w),
    (t.wembTree W).toExpr.skel = t.toExpr.skel.map (wembCouponNat (R := R)) wemb
  | _, .node e hw => by
    simp only [PrintedTree.wembTree, PrintedTree.toExpr, skel_wembExpr]
  | _, .insert s e hw => by
    simp only [PrintedTree.wembTree, PrintedTree.toExpr_castTree, Expr.skel_castExpr, PrintedTree.toExpr,
      Expr.skel, PrintedTree.skel_wembTree s, skel_wembExpr, ExprSkel.map, List.map_append, List.map_nil]
  | _, .read s => by
    simp only [PrintedTree.wembTree, PrintedTree.toExpr_castTree, Expr.skel_castExpr, PrintedTree.toExpr,
      Expr.skel, PrintedTree.skel_wembTree s, ExprSkel.map, List.map_append, List.map_cons, List.map_nil]
  | _, .juxtapose s s' => by
    simp only [PrintedTree.wembTree, PrintedTree.toExpr_castTree, Expr.skel_castExpr, PrintedTree.toExpr,
      Expr.skel, PrintedTree.skel_wembTree s, PrintedTree.skel_wembTree s', ExprSkel.map]

/-- **The map of the image of a tree is the image of its map.** -/
theorem PrintedTree.toExpr_wembTree {w : List (Fin R.letters)} (t : PrintedTree R.signature N w) :
    (t.wembTree W).toExpr = wembExpr W t.toExpr :=
  Expr.eq_of_skel_eq (by rw [PrintedTree.skel_wembTree, skel_wembExpr])

/-- **The clusters of the image of a tree are its clusters.** -/
theorem PrintedTree.clusters_wembTree : ∀ {w : List (Fin R.letters)} (t : PrintedTree R.signature N w),
    (t.wembTree W).clusters = t.clusters
  | _, .node (w := w) e hw => by
    simp [PrintedTree.wembTree, PrintedTree.clusters]
  | _, .insert s e hw => by
    simp [PrintedTree.wembTree, PrintedTree.clusters_castTree, PrintedTree.clusters,
      PrintedTree.clusters_wembTree s]
  | _, .read s => by
    simp [PrintedTree.wembTree, PrintedTree.clusters_castTree, PrintedTree.clusters,
      PrintedTree.clusters_wembTree s]
  | _, .juxtapose s s' => by
    simp [PrintedTree.wembTree, PrintedTree.clusters_castTree, PrintedTree.clusters,
      PrintedTree.clusters_wembTree s, PrintedTree.clusters_wembTree s']

/-- A factorization through an interval carried along an equality of expressions. -/
theorem hullFactAny_congr {R' : RecordDatum L} {laws' : R'.Laws} {w : List (Fin R'.letters)}
    {E E' : Expr R'.signature [] w} (h : E = E') {lo len : ℕ}
    (hf : ∀ ℓ : Expr.Labels R'.Perms R'.readerCount E, HullFactAny laws' E ℓ lo len) :
    ∀ ℓ : Expr.Labels R'.Perms R'.readerCount E', HullFactAny laws' E' ℓ lo len := by
  subst h
  exact hf

/-- **The image of a tree map factors through the hull of every nonempty cluster**, at every labelling. -/
theorem hullFactAny_wembExpr_treeExpr (hW : W.Laws) (laws : R.Laws) {word : List (Fin R.letters)}
    (u : PrintedTreeMap R N word)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W u.treeExpr))
    (q : List ℕ) (hq : q ∈ u.tree.clusters) (hne : q ≠ []) :
    HullFactAny (adjoinWire_laws laws hW) (wembExpr W u.treeExpr) ℓ (lo q) (len q) := by
  have hE : Bend.readAll (u.tree.wembTree W).toExpr = wembExpr W u.treeExpr := by
    rw [PrintedTree.toExpr_wembTree, PrintedTreeMap.treeExpr, wembExpr_readAll]
  refine hullFactAny_congr hE (fun ℓ' => ?_) ℓ
  refine printedTree_hullFactAny_readAll (u.tree.wembTree W) ℓ' q ?_ hne
  rw [PrintedTree.clusters_wembTree]
  exact hq

end Wire

end SymPlGH.Paper.EntryForm
