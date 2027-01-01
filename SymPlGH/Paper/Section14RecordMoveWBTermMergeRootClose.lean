module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsValue

/-!
# The unshaded bigon on records: closing the dead root crossing after the merge (Theorem 14.10, `The diagram`)

When the tree of the vertex of `i` keeps no leaf below the root crossing `ρ = (κ, p, inv)` of the visit after the
merge, the near item of `ρ` is followed by its far item in the merged face, reading `X^∨ X` for the string `X` of the
crossing. The content is closed there (`Record.mgClose` across the string of `p` read for `!inv`), the two items are
removed from the readings and the vertex tree becomes the empty equality tensor (`Record.rootCloseOp`).

* `Record.rootCloseOp_spec`: the closed content with its form; at most one program node and two expression nodes.
* `Record.mergeCloseRoot`: the merge, then the dead root closed when the tree of the vertex of `i` keeps no leaf below
  it (the orientation of the crossing read off the trees).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The dead root crossing `ρ = (κ, p, inv)` of the vertex `v` closed** in the face `fi` at the letter `pos` (its near
item followed by its far item), then its two items and the crossing removed. -/
def Record.rootCloseOp (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) : Record :=
  let r₁ := r.mgClose fi pos ρ.2.1 (!ρ.2.2)
  { r₁ with
    faces := r₁.faces.map fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)
    vertexTrees := r₁.vertexTrees.map fun w => if w.1 = v then (w.1, .equality .nil) else w }

/-- **The dead root closed** (`Record.rootCloseOp`), when the content of the face reads `Y₁ X^∨ X Y₂` with `|Y₁| = pos`
and `X` the string of the crossing: the program grows by at most one node, the expressions by two; the new content
has the sound form `mgCForm` with the same wires and a generated map; its value is the old content closed; the earlier
nodes keep their values; the readings lose the items of the key of `ρ`, the vertex `v` gets the empty equality tensor. -/
theorem Record.rootCloseOp_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {r : Record} {fi : ℕ} {fm : BVForm}
    (hr : FaceRot K Kt letters bank r fi fm) (hnd : (r.forms.map BVForm.node).Nodup)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) (v : ℕ) {ρ : ℕ × ℕ × Bool}
    (hp : ρ.2.1 < r.program.length) {Y₁ Y₂ : Word}
    (hv : (nodeValue K r fm.node).tgt = Y₁ ++ ((WordNode.dualWord (crossWord r.program ρ.2.1 ρ.2.2) ++
      crossWord r.program ρ.2.1 ρ.2.2) ++ Y₂)) :
    ∃ more : WordProgram, ∃ es : List ENode,
      r.rootCloseOp fi Y₁.length v ρ = { r with
        program := r.program ++ more
        exprs := r.exprs ++ es
        faces := (r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1))).map
          fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)
        forms := r.forms.map (fun h => if h.node = fm.node then mgCForm r fm else h)
        vertexTrees := r.vertexTrees.map fun w => if w.1 = v then (w.1, .equality .nil) else w } ∧
      nodeValue K (r.rootCloseOp fi Y₁.length v ρ) (r.exprs.length + 1) =
        NVal.closeOut K.A.dim Y₁.length (crossWord r.program ρ.2.1 ρ.2.2).length (nodeValue K r fm.node) ∧
      (nodeValue K (r.rootCloseOp fi Y₁.length v ρ) (r.exprs.length + 1)).tgt = Y₁ ++ Y₂ ∧
      FormSoundAt K Kt (r.rootCloseOp fi Y₁.length v ρ) (mgCForm r fm) ∧
      (Gen (nodeValue K r fm.map) → Gen (nodeValue K (r.rootCloseOp fi Y₁.length v ρ) r.exprs.length)) ∧
      (∀ i < r.exprs.length, nodeValue K (r.rootCloseOp fi Y₁.length v ρ) i = nodeValue K r i) ∧
      more.length ≤ 1 ∧ es.length = 2 ∧
      (∀ q < (r.program ++ more).length, (r.program ++ more).word q ≠ []) ∧
      (∀ e ∈ es, e.NodesBelow (r.program ++ more).length) ∧
      FaceRot K Kt letters bank (r.mgClose fi Y₁.length ρ.2.1 (!ρ.2.2)) fi (mgCForm r fm) := by
  have hX : crossWord r.program ρ.2.1 (!ρ.2.2) = WordNode.dualWord (crossWord r.program ρ.2.1 ρ.2.2) :=
    crossWord_not' _ _ _
  have hv' : (nodeValue K r fm.node).tgt = Y₁ ++ ((crossWord r.program ρ.2.1 (!ρ.2.2) ++
      WordNode.dualWord (crossWord r.program ρ.2.1 (!ρ.2.2))) ++ Y₂) := by
    rw [hX, dualWord_dualWord]; exact hv
  obtain ⟨more, es, hsh, hfr, hval, hkeep, hm, he, hne', hgen, hbel⟩ :=
    Record.mgClose_spec hK hdim PL M hr hnd hne hp (!ρ.2.2) hv'
  have hlen : (crossWord r.program ρ.2.1 (!ρ.2.2)).length = (crossWord r.program ρ.2.1 ρ.2.2).length := by
    rw [hX, length_dualWord']
  have hvC : ∀ j, nodeValue K (r.rootCloseOp fi Y₁.length v ρ) j =
      nodeValue K (r.mgClose fi Y₁.length ρ.2.1 (!ρ.2.2)) j := fun j => rfl
  refine ⟨more, es, ?_, ?_, ?_, ?_, fun g => ?_, fun j hj => ?_, hm, he, hne', hbel, hfr⟩
  · unfold Record.rootCloseOp; simp only; rw [hsh]
  · rw [hvC, hval, hlen]
  · rw [hvC, hval, closeOut_tgt_mg _ _ hv']
  · exact hfr.sound.of_eq rfl rfl
  · rw [hvC]; exact hgen g
  · rw [hvC, hkeep j hj]

/-- **The merge with the dead root closed**: the merge (`Record.mergeOp`), then, when the visit reached the vertex of
`i` with the root crossing `ρ` and its tree keeps no leaf below `ρ` after the chain of the deleted `P` is dropped, the
dead root closed in the merged face at the letters of `U` (`Record.rootCloseOp`), at the surviving dart of `P`. -/
def Record.mergeCloseRoot (r : Record) (ops : KitFormOps K Kt letters bank Gen) (i : ℕ) (vis : Bool) : Record :=
  match r.mgRoot i vis with
  | some ρ =>
    if ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 then
      (r.mergeOp i vis ops).rootCloseOp
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgU i).map r.itemPair)).length
        (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩)
    else r.mergeOp i vis ops
  | none => r.mergeOp i vis ops

theorem Record.mergeCloseRoot_dead (r : Record) (ops : KitFormOps K Kt letters bank Gen) (i : ℕ) (vis : Bool)
    {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ) (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0) :
    r.mergeCloseRoot ops i vis = (r.mergeOp i vis ops).rootCloseOp
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgU i).map r.itemPair)).length
        (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) := by
  unfold Record.mergeCloseRoot; rw [hρ]; simp only [hd, if_true]

theorem Record.mergeCloseRoot_live (r : Record) (ops : KitFormOps K Kt letters bank Gen) (i : ℕ) (vis : Bool)
    (h : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) :
    r.mergeCloseRoot ops i vis = r.mergeOp i vis ops := by
  unfold Record.mergeCloseRoot
  cases hρ : r.mgRoot i vis with
  | none => rfl
  | some ρ => simp only [h ρ hρ, if_false]

end SymPlGH.Paper.Section14Record
