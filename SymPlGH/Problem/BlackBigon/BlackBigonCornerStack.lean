module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCut

/-!
# Separate all the strips around one original black flag

Product frames leave each sibling on its original side. Unary
frames contribute two visits of their original packet, starting
with the innermost frame. The bare flag stays between the arcs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

/-- The two sides of the selected flag and the original strip
address and first new visit for every reopened unary frame. -/
structure BlackBigonCornerStack where
  before : ProjectedHostTree
  after : ProjectedHostTree
  visits : List (ℕ × ℕ)

namespace BlackBigonCornerStack

/-- The projected host tree filling a corner stack. -/
def fill (arcs : BlackBigonCornerStack) (mark : LiveHostProjectorMark) (hints : List Unit) : ProjectedHostTree :=
  .binary () [] arcs.before (.binary () [] (bareProjectedHostFlag mark hints) arcs.after)

end BlackBigonCornerStack

namespace ProjectedHostCornerContext

/-- Separate the path from the leaf outwards. A unary frame
keeps the exact old source and allocates both appearances once. -/
def splitCornerStack (first : ℕ) : ProjectedHostCornerContext → BlackBigonCornerStack
  | .hole _ => ⟨.leaf none [],.leaf none [],[]⟩
  | .strip address hints child =>
    let old := child.splitCornerStack first
    let fresh := first+2*old.visits.length
    ⟨.unary fresh hints old.before,.unary (fresh+1) hints old.after,old.visits ++ [(address,fresh)]⟩
  | .leftFactor hints child right =>
    let old := child.splitCornerStack first
    ⟨old.before,.binary () hints old.after right,old.visits⟩
  | .rightFactor hints left child =>
    let old := child.splitCornerStack first
    ⟨.binary () hints left old.before,old.after,old.visits⟩

/-- The sources of the visits of the split corner stack are the enclosing strip addresses of the
    context in reverse order. -/
theorem splitCornerStack_sources (first : ℕ) (context : ProjectedHostCornerContext) :
    (context.splitCornerStack first).visits.map Prod.fst = context.enclosingStripAddresses.reverse := by
  induction context with
  | hole => rfl
  | strip address hints child ih =>
    simp only [splitCornerStack,enclosingStripAddresses,List.map_append,ih,List.map_cons,List.map_nil,List.reverse_cons]
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih

/-- The `j`-th visit of a split corner stack from `first` carries the address `first + 2 j`. -/
theorem splitCornerStack_numbered (first : ℕ) (context : ProjectedHostCornerContext) :
    let visits := (context.splitCornerStack first).visits
    ∀ j : Fin visits.length, (visits.get j).2 = first+2*j.val := by
  induction context with
  | hole => exact fun j => j.elim0
  | strip address hints child ih =>
    let old := (child.splitCornerStack first).visits
    change ∀ j : Fin (old ++ [(address,first+2*old.length)]).length,
      ((old ++ [(address,first+2*old.length)]).get j).2 = first+2*j.val
    intro j
    by_cases below : j.val < old.length
    · change ((old ++ [(address,first+2*old.length)])[j.val]).2 = _
      rw [List.getElem_append_left below]
      exact ih ⟨j.val,below⟩
    · have same : j.val = old.length := by
        have fits := j.isLt
        simp only [List.length_append,List.length_singleton] at fits
        omega
      have exactRow : ((old ++ [(address,first+2*old.length)])[j.val]?) =
          some (address,first+2*old.length) := by
        rw [same,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
      have read : (old ++ [(address,first+2*old.length)])[j.val] = (address,first+2*old.length) :=
        Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans exactRow)
      change ((old ++ [(address,first+2*old.length)])[j.val]).2 = _
      exact (congrArg Prod.snd read).trans (congrArg (fun i => first+2*i) same.symm)
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih

/-- Every enclosing strip address occurs, with some hints, as a strip token in the postorder of the
    context at any mark. -/
theorem enclosingStripAddresses_tokens (context : ProjectedHostCornerContext) (mark : LiveHostProjectorMark) :
    ∀ address ∈ context.enclosingStripAddresses, ∃ hints,
      (.inr (.inl (address,hints)) : ProjectedHostToken) ∈ (context.atMark mark).postorder := by
  induction context with
  | hole => exact fun _ found => (List.not_mem_nil found).elim
  | strip original hints child ih =>
    intro address found
    rcases List.mem_cons.mp found with rfl | below
    · exact ⟨hints,List.mem_append_right _ List.mem_cons_self⟩
    · obtain ⟨choices,used⟩ := ih address below
      exact ⟨choices,List.mem_append_left _ used⟩
  | leftFactor hints child right ih =>
    intro address found
    obtain ⟨choices,used⟩ := ih address found
    exact ⟨choices,List.mem_append_left _ (List.mem_append_left _ used)⟩
  | rightFactor hints left child ih =>
    intro address found
    obtain ⟨choices,used⟩ := ih address found
    exact ⟨choices,List.mem_append_left _ (List.mem_append_right _ used)⟩

end ProjectedHostCornerContext

end SymPlGH.Record
