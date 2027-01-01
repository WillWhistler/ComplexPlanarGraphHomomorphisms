module

public import SymPlGH.Paper.Section14RecordMoveWLPMembers

/-!
# Every field of the record after the move at an unshaded doubled leaf (Lemma 14.11)

`wlpStep_all` unfolds the move: the dart code, the trees, the stretches, the program and the expressions (written by
`wlpContent`), the faces and the forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The new items written into the face beyond: those of the hanging trees of the leaf and the readout leaf. -/
def Record.wlpNew (lk : LeafEmission) (r : Record) (d : ℕ) : List RItem :=
  (r.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems (wlpReadout lk r d)

/-- The number of nodes before the content of the face beyond: the old ones and those of the emitted vector. -/
def Record.wlpBase (lk : LeafEmission) (r : Record) (d : ℕ) : ℕ := r.exprs.length + (lk.exprs r d).length

/-- **Every field of the record after the move.** -/
theorem wlpStep_all {K : RecordKit} {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {letters' : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt' letters' bank Gen} {lk : LeafEmission}
    {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      r'.graph = r.graph.leafGraph d ∧
      r'.vertexTrees = r.leafVertexTrees d (hubAfter (wlpReadout lk r d) th) ∧
      r'.stretches = r.leafStretches d ∧ r'.q = r.q ∧
      r'.program = (wlpContent ops lk r d U (r.wlpNew lk d)).1.program ∧
      r'.exprs = (wlpContent ops lk r d U (r.wlpNew lk d)).1.exprs ∧
      r'.faces = r.faces.filterMap (fun f => if d ∈ f.1 then none
        else if r.graph.leafKi d ∈ f.1 then
          some (f.1.map (r.graph.leafRank d),
            (f.2.1.map (dropSide U true)).modify ((r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d))
              (fun e => e.take (r.stretchItems (r.graph.R (r.graph.leafKi d))).length ++ r.wlpNew lk d ++
                e.drop (r.stretchItems (r.graph.R (r.graph.leafKi d))).length),
            (wlpContent ops lk r d U (r.wlpNew lk d)).2.node)
        else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2)) ∧
      r'.forms = (r.forms.filter fun h => !(decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2) ||
          decide (h.node = (r.faceWith d).2.2))) ++ [(wlpContent ops lk r d U (r.wlpNew lk d)).2] := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · rw [hs] at h
    injection h with h
    subst h
    exact ⟨U, cz, th, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SymPlGH.Paper.Section14Record
