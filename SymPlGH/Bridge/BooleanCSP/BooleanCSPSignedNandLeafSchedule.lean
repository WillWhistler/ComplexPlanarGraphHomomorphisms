module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandCandidateRawRows
public import SymPlGH.Source.Map.MapMarkerLeafAttachment

/-!
# Physical unary-leaf insertion sites for the signed-NAND incidence map

Each unary occurrence is attached after the latest previously
available scope port at its source variable. The first unary at a
vertex with no binary port becomes a separate one-edge component;
later unaries there attach to the existing unary port. The site is
chosen from the same LR-plus-unary source rows printed by the paid
compiler, and is always earlier than the new unary's edge ID.

The generic marker-leaf surgery preserves planarity of a supplied
binary subdivision base. Matching its complete rotation and pairing
tables to the printed RawCode is the remaining geometric comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The declared source variable of a physical unary occurrence. -/
def caiFuSignedNandUnaryVertex
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) : Fin g.vertices :=
  ⟨g.unaries[index.val].1,
    (hg.2 g.unaries[index.val]
      (List.getElem_mem index.isLt)).1⟩

/-- All physical ports at this variable before unary occurrence
`index`, in the final source rotation order. -/
noncomputable def caiFuSignedNandUnaryPriorPorts
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) : List ℕ :=
  let vertex := caiFuSignedNandUnaryVertex g hg index
  let row := (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt)
  row.filter (fun id =>
    decide (id < 2 * g.edges.length + index.val))

/-- Before unary `index`, the source rotation consists of the complete
computed binary LR row followed by the earlier unary IDs at this
variable. The filter never removes a binary port. -/
theorem caiFuSignedNandUnaryPriorPorts_eq
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) :
    let vertex := caiFuSignedNandUnaryVertex g hg index
    caiFuSignedNandUnaryPriorPorts g hg index =
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
          rw [caiFuSignedNandLREdgeRows_length]
          exact vertex.isLt) ++
      (((caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
          rw [caiFuSignedNandUnaryRowsProgram_length]
          exact vertex.isLt)).filter
        (fun id => decide
          (id < 2 * g.edges.length + index.val))) := by
  let vertex := caiFuSignedNandUnaryVertex g hg index
  dsimp only [caiFuSignedNandUnaryPriorPorts]
  rw [caiFuSignedNandPlanarCandidateRows_get, List.filter_append]
  have hbinary :
      List.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val))
        ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
          rw [caiFuSignedNandLREdgeRows_length]
          exact vertex.isLt)) =
        (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
          rw [caiFuSignedNandLREdgeRows_length]
          exact vertex.isLt) := by
    apply List.filter_eq_self.mpr
    intro id hmem
    have hsmall := caiFuSignedNandLREdgeRows_id_lt
      g hg vertex id hmem
    exact decide_eq_true (by omega)
  rw [hbinary]

/-- The most recent physical port at this variable before unary
occurrence `index`. Its absence means the variable has no binary port
and no earlier unary leaf. -/
noncomputable def caiFuSignedNandUnaryLeafSite
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) : Option ℕ :=
  (caiFuSignedNandUnaryPriorPorts g hg index).getLast?

/-- No attachment site exists exactly when this variable has no
physical port before the selected unary occurrence. -/
theorem caiFuSignedNandUnaryLeafSite_eq_none_iff
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) :
    caiFuSignedNandUnaryLeafSite g hg index = none ↔
      caiFuSignedNandUnaryPriorPorts g hg index = [] := by
  unfold caiFuSignedNandUnaryLeafSite
  cases hrow : caiFuSignedNandUnaryPriorPorts g hg index with
  | nil => simp
  | cons head tail => simp

/-- A selected site is earlier than the new unary edge and its
flattened source scope entry names exactly the same variable. -/
theorem caiFuSignedNandUnaryLeafSite_source
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite g hg index =
      some site) :
    site < 2 * g.edges.length + index.val ∧
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[site]? =
        some (caiFuSignedNandUnaryVertex g hg index).val := by
  let vertex := caiFuSignedNandUnaryVertex g hg index
  let row := (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt)
  have hlast : site ∈
      (caiFuSignedNandUnaryPriorPorts g hg index).getLast? := by
    simpa [caiFuSignedNandUnaryLeafSite] using hsite
  obtain ⟨hnonempty, hlastValue⟩ :=
    List.mem_getLast?_eq_getLast hlast
  have hmember : site ∈
      row.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val)) := by
    change site ∈ caiFuSignedNandUnaryPriorPorts g hg index
    rw [hlastValue]
    exact List.getLast_mem hnonempty
  obtain ⟨hrow, hsmall⟩ := List.mem_filter.mp hmember
  refine ⟨of_decide_eq_true hsmall, ?_⟩
  exact caiFuSignedNandPlanarCandidateRows_scopeAt
    g hg vertex site hrow

/-- The surgery schedule uses exactly the source-selected old left
dart; the bounds check keeps it total on arbitrary intermediate maps.
If no port precedes a unary, the schedule starts one separate marker
edge component. -/
noncomputable def caiFuSignedNandUnaryLeafSchedule
    (g : MixedCode) (hg : g.Valid 1 1) :
    MapCode.MarkerLeafSchedule :=
  fun index map =>
    if h : index < g.unaries.length then
      match caiFuSignedNandUnaryLeafSite g hg ⟨index, h⟩ with
      | none => none
      | some site =>
          if hbound : 2 * site < map.dartCount then
            some ⟨2 * site, hbound⟩
          else none
    else none

/-- Every selected site remains a valid old left dart at its physical
insertion step. The base has two darts per binary CSP scope edge. -/
theorem caiFuSignedNandUnaryLeafSchedule_selected
    (g : MixedCode) (hg : g.Valid 1 1)
    (base : MapCode)
    (hbase : base.dartCount = 4 * g.edges.length)
    (index : Fin g.unaries.length) (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite g hg index =
      some site) :
    (caiFuSignedNandUnaryLeafSchedule g hg) index.val
      ((caiFuSignedNandUnaryLeafSchedule g hg).build
        index.val base) =
      some ⟨2 * site, by
        have hcount :=
          (caiFuSignedNandUnaryLeafSchedule g hg).build_dartCount
            index.val base
        have hsmall :=
          (caiFuSignedNandUnaryLeafSite_source
            g hg index site hsite).1
        omega⟩ := by
  have hcount :=
    (caiFuSignedNandUnaryLeafSchedule g hg).build_dartCount
      index.val base
  have hsmall :=
    (caiFuSignedNandUnaryLeafSite_source
      g hg index site hsite).1
  have hbound : 2 * site <
      ((caiFuSignedNandUnaryLeafSchedule g hg).build
        index.val base).dartCount := by
    omega
  simp [caiFuSignedNandUnaryLeafSchedule,
    index.isLt, hsite, hbound]

/-- A unary with no earlier port starts one separate plane marker
component at that physical step. -/
theorem caiFuSignedNandUnaryLeafSchedule_isolated
    (g : MixedCode) (hg : g.Valid 1 1)
    (base : MapCode) (index : Fin g.unaries.length)
    (hsite : caiFuSignedNandUnaryLeafSite g hg index = none) :
    (caiFuSignedNandUnaryLeafSchedule g hg) index.val
      ((caiFuSignedNandUnaryLeafSchedule g hg).build
        index.val base) = none := by
  simp [caiFuSignedNandUnaryLeafSchedule, index.isLt, hsite]

/-- All unary occurrences can be added without destroying the
planarity of the concrete binary subdivision base map. -/
theorem caiFuSignedNandUnaryLeafSchedule_isPlanar
    (g : MixedCode) (hg : g.Valid 1 1)
    (base : MapCode) (hplane : base.IsPlanar) :
    ((caiFuSignedNandUnaryLeafSchedule g hg).build
      g.unaries.length base).IsPlanar :=
  (caiFuSignedNandUnaryLeafSchedule g hg).build_isPlanar
    g.unaries.length base hplane

end SymPlGH.Bridge
