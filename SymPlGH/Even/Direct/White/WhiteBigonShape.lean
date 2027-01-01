module

public import SymPlGH.Even.Direct.White.WhiteBigonWriter
public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Even.Direct.PhysicalCheckerboard

/-!
# The tag-3 value from the well-formed drawing

See Section 14. `macroDenote_whiteBigonWrite` takes the
bookkeeping of the region as hypotheses (the six old nodes occur once, the untouched nodes
avoid the four internal ribbons, the other ribbons of the region are boundary ribbons). In a
well-formed drawing (`Macro.WellFormed`: every ribbon at exactly two ports) these follow from
the positions of the six nodes alone: every internal ribbon already has its two ports in the
region, so a third occurrence anywhere would give a ribbon three ports.

`macroDenote_whiteBigon_wellFormed`: for a well-formed drawing containing the two COPY nodes
(at distinct positions) and the four corners of a bare white bigon, `Z_prog` is `T` times
`Z_prog` of the written drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The ribbon names at the ports of a list of nodes, with multiplicity. -/
def portList (vs : List MacroVertex) : List ℕ := vs.flatMap fun v => v.2.map Prod.fst

/-- The count of a name in the port list of a subpermutation is at most its count in the nodes. -/
theorem portList_count_le {R nodes : List MacroVertex} (h : R.Subperm nodes) (e : ℕ) :
    (portList R).count e ≤ (portList nodes).count e := by
  obtain ⟨R',perm,sub⟩ := h
  unfold portList
  rw [← (perm.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq e]
  exact (sub.flatMap _).count_le e

/-- The port list of a cons is the ports of the head followed by the port list. -/
theorem portList_cons (v : MacroVertex) (R : List MacroVertex) :
    portList (v :: R) = v.2.map Prod.fst ++ portList R := rfl

/-- The ports of a copy node are its legs. -/
theorem ports_copyNode (L : PhysicalLabels) (legs : List ℕ) : (copyNode L legs).2.map Prod.fst = legs := by
  simp only [copyNode,List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id legs)

/-- In a well-formed drawing every ribbon has at most two ports in any sub-multiset of the
nodes. -/
theorem count_le_two {m : Macro} (wf : Macro.WellFormed m) {R : List MacroVertex}
    (sub : R.Subperm m.2.2) (e : ℕ) : (portList R).count e ≤ 2 := by
  by_cases named : e ∈ m.ribbonNames
  · exact (portList_count_le sub e).trans (wf.twice e named).le
  · have zero : (portList m.2.2).count e = 0 := by
      refine List.count_eq_zero.mpr fun mem => named ?_
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp mem
      obtain ⟨port,hport,rfl⟩ := List.mem_map.mp hp
      exact wf.ports v hv port hport
    have := portList_count_le sub e
    omega

/-- A member of a list has count at least one. -/
theorem one_le_count {l : List ℕ} {e : ℕ} (h : e ∈ l) : 1 ≤ l.count e := List.count_pos_iff.mpr h

end SymPlGH.Record.Direct
