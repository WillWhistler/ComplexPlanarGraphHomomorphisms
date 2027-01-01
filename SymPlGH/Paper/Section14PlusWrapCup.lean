module

public import SymPlGH.Paper.Section14PlusWrapAddress
public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14PlusWrapItem
public import SymPlGH.Paper.Section14PlusWrapOwnProgram

/-! Reading compressed wrap keys at rotations and rotated maps. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- Link a nonempty string in the disc to its original compressed cup. -/
structure WrapCup (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (q : ℕ × Bool) (o : ℕ) (X : Word) : Prop where
  leaf : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0
  below : q.1 < Cat.n0 r.program
  pos : 0 < Record.flen Cat K r q.1
  word : X = portWordAt (Record.tws Cat K r) q

variable {i o : ℕ}

/-- In a rotation the cup offset counts the **ports** after the item, before reversing the port list. -/
theorem WrapNodeAt.rotate_cup (h : WrapNodeAt Cat K r i o) (hwt : r.WellTyped K) {a k : ℕ}
    (hi : r.exprs[i]? = some (.rotate a k))
    {la c : List Item × List Item} (hla : r.exprLegs K a = some la)
    (hc : splitItems r.program k la.2 = some c)
    {pre post : List Item} {p : ℕ} {b : Bool} (he : c.1 = pre ++ .node p b :: post)
    (hne : WordNode.dualWord (discLetters Cat r.program [.node p b]) ≠ []) :
    WrapCup Cat K r (Cat.flatAddr r.program p, !b)
      (o + 2 * (Cat.ports r.program post).length)
      (WordNode.dualWord (discLetters Cat r.program [.node p b])) := by
  obtain ⟨-, hX, hL, hw, hj, -⟩ := p36_wrapNode_rotate Cat hwt
    (a := a) (k := k) (c := c) (by rw [hla]; exact hc) he hne
  exact ⟨(h.rotate hi hla hc).cupPorts_leaf hj, hX, hL, hw⟩

/-- In a rotated map the cups follow the compressed identity block, even for an empty port. -/
theorem WrapNodeAt.rotMap_cup (h : WrapNodeAt Cat K r i o) {tR tL a k : ℕ}
    (hi : r.exprs[i]? = some (.rotMap tR tL a k))
    {lR lL lJ cR cL cJ : List Item × List Item}
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K a = some lJ)
    (hj : splitItems r.program k lJ.2 = some cJ)
    (hr : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hl : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (hall : cJ.1.all (itemIsNode r.program) = true) {j : ℕ} {q : ℕ × Bool}
    (hq : (rotPorts Cat r.program cJ.1)[j]? = some q) (hne : Cat.pws r.program [q] ≠ []) :
    WrapCup Cat K r q ((o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length) + 2 * j)
      (Cat.pws r.program [q]) := by
  obtain ⟨hX, hlen, hw, hp, -⟩ := p36_rotWrap_port Cat K r hall hq hne
  exact ⟨(h.rotMap hi hR hL hJ hj hr hl).cupPorts_leaf hp, hX, hlen, hw⟩

variable {q : ℕ × Bool} {X : Word}

/-- The own occurrence is in range and on the correct ribbon, its signed right endpoint
is on the compressed cup, and the program prints its slot queries. -/
theorem WrapCup.occurrence (h : WrapCup Cat K r q o X)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) (Sl : Type) [Fintype Sl] :
    let B : OccBlock := ⟨o, 0, 0, q.2⟩
    let y : Occ := ([], encB B)
    let rd := Record.ribbonDiagram Cat K r
    let j := if q.2 then 0 else X.length - 1
    q.1 < rd.nNodes ∧ y ∈ rd.path q.1 ∧ Record.occOf Cat K r y = B ∧
    j < Record.flen Cat K r q.1 ∧
    blockLetter (Record.tws Cat K r) q.1 B j = (o, X.length - 1) ∧
    ((occAoKeyP Sl).comp bendOwnP).run (o, q.1, q.2) = aoKey (q.1, y) := by
  obtain ⟨hi, hm, hd⟩ := bend_own_mem_path_closed htr hcov hc hinv hflat
    (Or.inl rfl) h.leaf h.below h.pos
  have hne : X ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [h.word, length_portWordAt]
    exact h.pos
  obtain ⟨hj, hb, -⟩ := p36_wrapPort_right _ h.word o hne
  exact ⟨hi, hm, hd, hj, hb, bendAoKeyP_run Sl o q.1 q.2⟩

end SymPlGH.Paper.Section14Composite
