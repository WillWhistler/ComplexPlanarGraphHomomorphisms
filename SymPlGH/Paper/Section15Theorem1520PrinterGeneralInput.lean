module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralWire
public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralCodes
public import SymPlGH.Paper.Section15Theorem1520ClustersEntry

/-!
# The tree of a tree map with its tensors

See Section 15 (Theorem 15.20, Step 7: the procedure reads the tree of `u` with its tensors and labels).

A tree map `u` over a record datum is read in the datum with the wire `R⁺`, where its density is taken: the image
of its tree (`PrintedTree.wembTree`) read at every position (`PrintedTree.readAllT`), with its labels moved by `g⁻¹`
for a slot permutation `g` (`printLabels`). A dictionary of node tensors of `R⁺` covers the nodes of size at most `N`
(`PrintDict.Covers`) when the value of the image of every state on at most `N` letters, at every labelling, is a scalar
times an entry, twisted by its top label and right linear. The encoder of the dictionary (`PrintDict.enc`) chooses such
an entry and scalar. Then the moved term of the tree map in `R⁺` is the scalar of the tree times a map represented by
its distributed tree (`printTree_rep`). The printer input (`printInput`) lists, for every slot permutation, the
physical tree in preorder, the reader slots and the scalar, then the letters and the clusters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Labels along equal expressions -/

section Labels

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The labels of an expression read on an equal expression. -/
def labelsOfEq {u v : List (Fin n)} {e e' : Expr S u v} (h : e = e') (ℓ : Expr.Labels G readers e') :
    Expr.Labels G readers e :=
  cast (congrArg (Expr.Labels G readers) h.symm) ℓ

end Labels

/-- The term of an expression at labels read along an equality is the term of the equal expression. -/
theorem termX_labelsOfEq {R : RecordDatum L} (laws : R.Laws) {u v : List (Fin R.letters)}
    {e e' : Expr R.signature u v} (h : e = e') (ℓ : Expr.Labels R.Perms R.readerCount e') :
    R.termX laws e (labelsOfEq h ℓ) = R.termX laws e' ℓ := by
  subst h
  rfl

/-- The term of an expression at labels read along an equality is the term of the equal expression. -/
theorem termOf_labelsOfEq {R : RecordDatum L} (laws : R.Laws) {u v : List (Fin R.letters)}
    {e e' : Expr R.signature u v} (h : e = e') (ℓ : Expr.Labels R.Perms R.readerCount e') :
    SymPlGH.Evaluation.Odd.Record.termOf R laws e (labelsOfEq h ℓ) = SymPlGH.Evaluation.Odd.Record.termOf R laws e' ℓ := by
  subst h
  rfl

/-- **The moved term of a state carried to a word of pieces** is the carried moved term: for a state `t` on the word of
`U` equal to a state `t₀` on an equal word, with equal labels, its moved term is that of `t₀` carried to `U`. -/
theorem movedTerm_eq_ocast {R : RecordDatum L} (laws : R.Laws) (g : R.Perms) {w w' : List (Fin R.letters)}
    (hw : w' = w) (t : Expr R.signature [] w') (ℓ : Expr.Labels R.Perms R.readerCount t) (t₀ : Expr R.signature [] w)
    (ℓ₀ : Expr.Labels R.Perms R.readerCount t₀) (ht : HEq t t₀) (hℓ : HEq ℓ ℓ₀) :
    movedTerm laws g t ℓ = ocast R rfl hw.symm (movedTerm laws g t₀ ℓ₀) := by
  subst hw
  cases ht
  cases hℓ
  rw [ocast_rfl]

/-! ## The dictionaries of the printer -/

/-- **A dictionary of the printer** over the datum with the wire: entries of node tensors, an injective numbering
of the entries and of the slot permutations, and an entry used when no entry fits. -/
structure PrintDict (R : RecordDatum L) (W : R.WireLetters) where
  D : (R.adjoinWire W).NodeDict
  m : ℕ
  dc : D.idx → Fin m
  hdc : Function.Injective dc
  d : ℕ
  pc : (R.adjoinWire W).Perms → Fin d
  hpc : Function.Injective pc
  j₀ : D.idx

namespace PrintDict

variable {R : RecordDatum L} (laws : R.Laws) {W : R.WireLetters} (hW : W.Laws)

/-- **An entry and a scalar fit a node of `R⁺` at its labels**: the entry is on its word, twisted by its top label
and right linear, and the value of the node is the scalar times the entry. -/
def Fits {D : (R.adjoinWire W).NodeDict} {w : List (Fin (R.letters + 2))}
    (e : Expr (R.adjoinWire W).signature [] w)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount e) (jc : D.idx × L.K) : Prop :=
  ∃ h : D.word jc.1 = w,
    (R.adjoinWire W).termX (adjoinWire_laws laws hW) e ℓ = jc.2 • D.matAt jc.1 h ∧
    (R.adjoinWire W).Twisted (adjoinWire_laws laws hW) ((R.adjoinWire W).topLabel e ℓ) (D.matAt jc.1 h) ∧
    RightLin ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [])
      (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) w) (D.matAt jc.1 h)

/-- **The dictionary covers the nodes of size at most `N`**: at the image of every state on at most `N` letters and
every labelling some entry and scalar fit. -/
def Covers (N : ℕ) (pd : PrintDict R W) : Prop :=
  ∀ {w : List (Fin R.letters)} (e : Expr R.signature [] w), w.length ≤ N →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wembExpr W e),
      ∃ jc : pd.D.idx × L.K, Fits laws hW (wembExpr W e) ℓ jc

open Classical in
/-- **The encoder of a dictionary**: an entry and a scalar fitting the node, when there is one. -/
def enc (pd : PrintDict R W) : NodeEnc (R.adjoinWire W) pd.D := fun e ℓ =>
  if h : ∃ jc : pd.D.idx × L.K, Fits laws hW e ℓ jc then Classical.choose h else (pd.j₀, 0)

/-- The encoder is correct at every node at which some entry fits. -/
theorem correctAt_enc (pd : PrintDict R W) {w : List (Fin (R.letters + 2))}
    (e : Expr (R.adjoinWire W).signature [] w)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount e)
    (h : ∃ jc : pd.D.idx × L.K, Fits laws hW e ℓ jc) :
    NodeEnc.CorrectAt (adjoinWire_laws laws hW) (pd.enc laws hW) e ℓ := by
  have e1 : pd.enc laws hW e ℓ = Classical.choose h := by
    simp [enc, h]
  have := Classical.choose_spec h
  rw [← e1] at this
  exact this

/-- The physical codes of the dictionary. -/
abbrev codes (pd : PrintDict R W) : (R.adjoinWire W).XPhysCodes pd.D :=
  (R.adjoinWire W).xphysCodes pd.pc pd.dc pd.hpc pd.hdc

end PrintDict

/-! ## The tree of a tree map, read in the datum with the wire -/

variable {R : RecordDatum L} (W : R.WireLetters) {N : ℕ} {word : List (Fin R.letters)}

/-- **The state of a tree map in the datum with the wire**: the image of its tree read at every position. -/
abbrev wireState (u : PrintedTreeMap R N word) : Expr (R.adjoinWire W).signature [] (word.map wemb) :=
  Bend.readAll (u.tree.wembTree W).toExpr

/-- The state of a tree map in the datum with the wire is the image of its map. -/
theorem wireState_eq (u : PrintedTreeMap R N word) : wireState W u = wembExpr W u.treeExpr := by
  rw [wireState, PrintedTree.toExpr_wembTree, PrintedTreeMap.treeExpr, wembExpr_readAll]

/-- **The labels of the state of a tree map in the datum with the wire**: the images of its labels. -/
def wireLabels (u : PrintedTreeMap R N word) :
    Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (wireState W u) :=
  labelsOfEq (wireState_eq W u) (wembLabels W u.treeExpr u.labels)

/-- **The tree of a tree map in the datum with the wire**: the image of its tree, read at every position. -/
abbrev printTree (u : PrintedTreeMap R N word) : PrintedTree (R.adjoinWire W).signature N (word.map wemb) :=
  (u.tree.wembTree W).readAllT

/-- The map of the tree of a tree map in the datum with the wire is its state there. -/
theorem toExpr_printTree (u : PrintedTreeMap R N word) : (printTree W u).toExpr = wireState W u :=
  PrintedTree.toExpr_readAllT _

/-- **The labels of the tree of a tree map, moved by `g⁻¹`**: the labels of its state moved by `g⁻¹`. -/
def printLabels (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) :
    Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (printTree W u).toExpr :=
  labelsOfEq (toExpr_printTree W u) (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u))

/-- The tree of a tree map in the datum with the wire has the clusters of its tree. -/
theorem clusters_printTree (u : PrintedTreeMap R N word) : (printTree W u).clusters = u.tree.clusters := by
  rw [printTree, PrintedTree.clusters_readAllT, PrintedTree.clusters_wembTree]

variable (laws : R.Laws) (hW : W.Laws)

/-- The term of the tree of a tree map at its labels moved by `g⁻¹` is the moved term of its state. -/
theorem termX_printTree (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) :
    (R.adjoinWire W).termX (adjoinWire_laws laws hW) (printTree W u).toExpr (printLabels W u g) =
      atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (movedTerm (adjoinWire_laws laws hW) g (wireState W u) (wireLabels W u)) :=
  termX_labelsOfEq _ _ _

/-- The term of the tree of a tree map at its labels moved by `g⁻¹` is the moved term of its state, as opened maps. -/
theorem termOf_printTree (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) :
    SymPlGH.Evaluation.Odd.Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (printTree W u).toExpr
        (printLabels W u g) = movedTerm (adjoinWire_laws laws hW) g (wireState W u) (wireLabels W u) :=
  termOf_labelsOfEq _ _ _

/-- **A covering dictionary is correct at the nodes of the tree of every tree map**, at all labels. -/
theorem nodesOK_printTree {pd : PrintDict R W} (hc : pd.Covers laws hW N) (u : PrintedTreeMap R N word)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (printTree W u).toExpr) :
    NodesOK (adjoinWire_laws laws hW) (pd.enc laws hW) (printTree W u) ℓ :=
  nodesOK_of_allNodes _ _ _ (PrintedTree.allNodes_readAllT _ _ (PrintedTree.allNodes_wembTree W _ _
    (PrintedTree.allNodes_of_bounded _ (fun e hw ℓ' => pd.correctAt_enc laws hW _ _ (hc e hw ℓ')) _))) ℓ

/-- **The moved term of a tree map in the datum with the wire is the scalar of its tree times a map represented by
the distributed tree of its tree** (Theorem 15.20, Step 7), at every slot permutation, for a covering dictionary. -/
theorem printTree_rep {pd : PrintDict R W} (hc : pd.Covers laws hW N) (u : PrintedTreeMap R N word)
    (g : (R.adjoinWire W).Perms) :
    ∃ M, atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
          (movedTerm (adjoinWire_laws laws hW) g (wireState W u) (wireLabels W u)) =
        xscalar (pd.enc laws hW) (printTree W u) (printLabels W u g) • M ∧
      (R.adjoinWire W).XFlatRep (adjoinWire_laws laws hW) pd.D M
        (xtreeOf (adjoinWire_laws laws hW) (pd.enc laws hW) (printTree W u) (printLabels W u g)) := by
  rw [← termX_printTree W laws hW u g]
  exact xtreeOf_rep_of_nodesOK _ _ _ _ (nodesOK_printTree W laws hW hc u _)

/-! ## The printer input of a tree map -/

/-- The slot permutations of the datum with the wire, listed once. -/
def permList : List (R.adjoinWire W).Perms := (Finset.univ : Finset (R.adjoinWire W).Perms).toList

/-- Every slot permutation is listed. -/
theorem mem_permList (g : (R.adjoinWire W).Perms) : g ∈ permList W :=
  Finset.mem_toList.2 (Finset.mem_univ g)

/-- **The distributed tree of a tree map at its labels moved by `g⁻¹`.** -/
abbrev printDTree (pd : PrintDict R W) (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) :
    Option (DTree (XNode (R.adjoinWire W) pd.D) × List (Option (Fin (R.letters + 2)))) :=
  xtreeOf (adjoinWire_laws laws hW) (pd.enc laws hW) (printTree W u) (printLabels W u g)

/-- **The physical tree of a tree map at its labels moved by `g⁻¹`, in preorder**, as the numbers of its node types;
empty when the term vanishes by rule 1. -/
def printPre (pd : PrintDict R W) (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) : List ℕ :=
  match printDTree W laws hW pd u g with
  | some A => (((R.adjoinWire W).xphysTreeOf (adjoinWire_laws laws hW) pd.D pd.codes A.1 A.2).preorder).map Fin.val
  | none => []

/-- **The reader slots of a tree map at its labels moved by `g⁻¹`**, position by position: `0` for no slot, `i + 1`
for the slot `i`. -/
def printSlots (u : PrintedTreeMap R N word) (g : (R.adjoinWire W).Perms) : List ℕ :=
  (List.range word.length).map fun q =>
    match readAllSlot (u.tree.wembTree W).toExpr (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)) q
    with
    | some i => i + 1
    | none => 0

/-- **The printer input of a tree map** (Theorem 15.20, Step 7: the tree of `u` with its tensors and labels): for
every slot permutation `g`, in the order of `permList`, whether the term at the labels moved by `g⁻¹` survives rule 1
(`(40, [1])` or `(40, [0])`), the physical tree in preorder (`(41, pre)`) and the reader slots (`(42, slots)`); then
the letters of the word in the datum with the wire (`(43, letters)`) and the clusters (`(16, c)`); and the scalars of
the trees, one for every slot permutation. -/
def printInput (pd : PrintDict R W) (u : PrintedTreeMap R N word) : List ExprToken × List L.K :=
  ((permList W).flatMap (fun g =>
      [(40, [if (printDTree W laws hW pd u g).isSome then 1 else 0]), (41, printPre W laws hW pd u g),
        (42, printSlots W u g)]) ++
    [(43, word.map fun a => (wemb a : Fin (R.letters + 2)).val)] ++ u.tree.clusters.map (fun c => (16, c)),
   (permList W).map fun g => xscalar (pd.enc laws hW) (printTree W u) (printLabels W u g))

end SymPlGH.Paper.EntryForm
