module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeCode
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeTrees
public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The unshaded bigon on records: the merge (Theorem 14.10)

The merge after the host visit, on a record, at the dart `i` of the bigon on the shore `L`, with the root crossing
`ρ` of the visit (absent when its strip is empty):

* the darts of the two edges of the bigon leave the code (`wbCode`), the darts are renumbered by rank;
* the trees of the two vertices lose the chains of the deleted corners (`RTree.dropAt`): the corner of the deleted
  `P` at `L⁻¹ L⁻¹ i` (bare or under its one crossing) and the bare corner of the deleted `Q` at `L⁻¹ (R i)`;
* the disk (the face of `i`) leaves the faces;
* in the face beyond the stem of the deleted `P` (the face of `L⁻¹ L⁻¹ i`), the entry of that dart reads the near
  side of the root crossing where it read the far side of the crossing of `P` (`mergeEntry`);
* the exponent drops by one.

The content of the face beyond is composed with the content of the disk separately (`Section14RecordMoveWBTermMergeContent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The darts of the merge -/

namespace DartCode

variable (c : DartCode) (i : ℕ)

/-- The dart of the deleted `P`: `L⁻¹ L⁻¹ i`. -/
def mgKz : ℕ := c.Linv (c.Linv i)

/-- The dart of the deleted `Q`: `L⁻¹ (R i)`. -/
def mgKb : ℕ := c.Linv (c.R i)

end DartCode

/-! ## The chain of the deleted `P` -/

/-- The key of the crossing of a chain on the corner `k`. -/
def RTree.chainKeyOf (k : ℕ) : RTree → Option ℕ
  | .crossing κ _ _ (.corner c) => if c = k then some κ else none
  | _ => none

/-- The key of the crossing of the chain on the corner `k` at the first child (or as the whole tree). -/
def RTree.bodyChainKey (k : ℕ) : RTree → Option ℕ
  | .equality (.cons a _) => a.chainKeyOf k
  | t => t.chainKeyOf k

/-- **The key of the crossing of the deleted `P`** in the tree of its vertex, below the root crossing when there is
one. -/
def RTree.pKey (root : Bool) (k : ℕ) (t : RTree) : Option ℕ :=
  if root then
    match t with
    | .crossing _ _ _ c => c.bodyChainKey k
    | t => t.bodyChainKey k
  else t.bodyChainKey k

/-- The items of the near side of the root crossing. -/
def rootItems (ρ : Option (ℕ × ℕ × Bool)) : List RItem := ρ.toList.map fun x => ⟨x.1, some false, x.2.1⟩

/-- **The entry beyond the stem after the merge**: after the `n₀` items of the stretch, the near side of the root
crossing in place of the far side of the crossing of the deleted `P` (when there is one). -/
def mergeEntry (n₀ : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (hasP : Bool) (en : List RItem) : List RItem :=
  en.take n₀ ++ rootItems ρ ++ (en.drop n₀).drop (if hasP then 1 else 0)

/-! ## The record after the merge, contents kept -/

namespace Record

variable (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))

/-- The name of the corner of the deleted `P`. -/
def mgKzN : ℕ := r.graph.cornerNames.getD (r.graph.mgKz i) 0

/-- The name of the corner of the deleted `Q`. -/
def mgKbN : ℕ := r.graph.cornerNames.getD (r.graph.mgKb i) 0

/-- The tree of the vertex of `i`, of `F i`, or of another vertex, after the merge (roots not yet renumbered). -/
def mgVertex (v : ℕ × RTree) : ℕ × RTree :=
  if v.1 = i then (r.graph.mgKz i, v.2.dropAt ρ.isSome (r.mgKzN i))
  else if v.1 = r.graph.F i then (r.graph.mgKb i, v.2.dropAt false (r.mgKbN i))
  else v

/-- The tree of the vertex of `i` (the default off the list). -/
def mgTreeX : RTree := ((r.vertexTrees.find? fun v => decide (v.1 = i)).map Prod.snd).getD (.equality .nil)

/-- The face of a dart. -/
def faceIdx (j : ℕ) : ℕ := r.faces.findIdx fun f => decide (j ∈ f.1)

/-- The entries of the face beyond the stem, with the entry of the dart of the deleted `P` merged. -/
def mgFaceB (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (f.1, f.2.1.modify (f.1.idxOf (r.graph.mgKz i))
    (mergeEntry (r.stretchItems (r.graph.R (r.graph.mgKz i))).length ρ
      ((r.mgTreeX i).pKey ρ.isSome (r.mgKzN i)).isSome), f.2.2)

/-- **The record after the merge, the contents kept**: the code `wbCode`, the trees without the chains of the deleted
corners, the stretches and faces on the surviving darts renumbered, the disk removed, the entry beyond the stem
merged, the exponent one less. -/
def mgBase : Record :=
  { graph := wbCode r.graph i
    vertexTrees := r.vertexTrees.map fun v =>
      ((rankBelow (ubKeep r.graph i) (r.mgVertex i ρ v).1), (r.mgVertex i ρ v).2)
    stretches := (r.stretches.filter fun s => ubKeep r.graph i s.1).map fun s => (rankBelow (ubKeep r.graph i) s.1, s.2)
    faces := (((r.faces.modify (r.faceIdx (r.graph.mgKz i)) (r.mgFaceB i ρ)).eraseIdx (r.faceIdx i)).map
      (renumberFace (ubKeep r.graph i)))
    program := r.program
    exprs := r.exprs
    forms := r.forms
    q := r.q - 1 }

end Record

end SymPlGH.Paper.Section14Record
