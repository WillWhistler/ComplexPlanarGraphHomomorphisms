module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandBinaryBaseCycle
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort

/-!
# Final unary row in the printed signed-NAND incidence code

When unary occurrence `index` is the last unary at its source
variable, its public scope port is the last entry of that variable's
complete cyclic row. All earlier binary and unary ports precede it,
including separate ports of loops and repeated unary labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Statement
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- A strictly increasing suffix after `value` contains only larger
values, even when an arbitrary earlier segment precedes `value`. -/
private theorem sortedLT_suffix_gt
    (before suffix : List ℕ) (value next : ℕ)
    (hrow : (before ++ value :: suffix).SortedLT)
    (hmem : next ∈ suffix) :
    value < next := by
  have htail : (value :: suffix).Pairwise (· < ·) := by
    have h := hrow.pairwise.drop (i := before.length)
    simpa only [List.drop_append_length] using h
  exact List.rel_of_pairwise_cons htail hmem

/-- If no later source unary names this variable, the sorted unary
suffix at the variable ends with the current public scope ID. -/
theorem caiFuSignedNandUnaryRow_final
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length)
    (hlast : ∀ later : Fin g.unaries.length,
      index.val < later.val →
        g.unaries[later.val].1 ≠
          g.unaries[index.val].1) :
    let vertex := caiFuSignedNandUnaryVertex g hg index
    ∃ before : List ℕ,
      (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
        rw [caiFuSignedNandUnaryRowsProgram_length]
        exact vertex.isLt) =
      before ++ [2 * g.edges.length + index.val] := by
  dsimp
  let vertex := caiFuSignedNandUnaryVertex g hg index
  let row := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
    rw [caiFuSignedNandUnaryRowsProgram_length]
    exact vertex.isLt)
  have hscopeBound :
      2 * g.edges.length + index.val <
        (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length]
    omega
  have hscope :
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[
        2 * g.edges.length + index.val] = vertex.val := by
    have h := caiFuSignedNand_unaryScopeID g index
    rw [List.getElem?_eq_getElem hscopeBound] at h
    exact Option.some.inj h
  have hmem : 2 * g.edges.length + index.val ∈ row :=
    (caiFuSignedNandUnaryRowsProgram_mem g vertex _).mpr
      ⟨by omega, ⟨hscopeBound, hscope⟩⟩
  obtain ⟨suffix, hsplit⟩ := sortedLT_split_at_member
    row (caiFuSignedNandUnaryRowsProgram_sorted g vertex)
    (2 * g.edges.length + index.val) hmem
  have hsuffix : suffix = [] := by
    by_contra hne
    obtain ⟨next, hnext⟩ := List.exists_mem_of_ne_nil suffix hne
    have hnextLarge : 2 * g.edges.length + index.val < next := by
      have hsorted :
          (row.filter (fun id =>
            decide (id < 2 * g.edges.length + index.val)) ++
            (2 * g.edges.length + index.val) :: suffix).SortedLT := by
        rw [← hsplit]
        exact caiFuSignedNandUnaryRowsProgram_sorted g vertex
      exact sortedLT_suffix_gt _ suffix _ next hsorted hnext
    have hnextMem : next ∈ row := by
      rw [hsplit]
      exact List.mem_append_right _ (by simp [hnext])
    obtain ⟨_, ⟨hnextBound, hnextValue⟩⟩ :=
      (caiFuSignedNandUnaryRowsProgram_mem g vertex next).mp
        hnextMem
    let laterIndex := next - 2 * g.edges.length
    have hlaterBound : laterIndex < g.unaries.length := by
      rw [caiFuSignedNand_scopeOccurrenceRow_length] at hnextBound
      dsimp [laterIndex]
      omega
    let later : Fin g.unaries.length :=
      ⟨laterIndex, hlaterBound⟩
    have hnextID : next = 2 * g.edges.length + later.val := by
      dsimp [later, laterIndex]
      omega
    have hscopeLater := caiFuSignedNand_unaryScopeID g later
    have hsame : g.unaries[later.val].1 =
        g.unaries[index.val].1 := by
      rw [← hnextID] at hscopeLater
      rw [List.getElem?_eq_getElem hnextBound] at hscopeLater
      exact (Option.some.inj hscopeLater).symm.trans hnextValue
    exact hlast later (by omega) hsame
  refine ⟨row.filter (fun id =>
    decide (id < 2 * g.edges.length + index.val)), ?_⟩
  simpa only [hsuffix, List.append_nil] using hsplit

/-- The current unary is the last port of the complete LR-plus-unary
variable row when no later unary occurs at that variable. -/
theorem caiFuSignedNandCandidateRow_finalUnary
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length)
    (hlast : ∀ later : Fin g.unaries.length,
      index.val < later.val →
        g.unaries[later.val].1 ≠
          g.unaries[index.val].1) :
    let vertex := caiFuSignedNandUnaryVertex g hg index
    (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt) =
      caiFuSignedNandUnaryPriorPorts g hg index ++
        [2 * g.edges.length + index.val] := by
  dsimp
  let vertex := caiFuSignedNandUnaryVertex g hg index
  obtain ⟨before, hlastUnary⟩ :=
    caiFuSignedNandUnaryRow_final g hg index hlast
  rw [caiFuSignedNandPlanarCandidateRows_get,
    caiFuSignedNandUnaryPriorPorts_eq g hg index]
  have hbefore : before =
      ((caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
        rw [caiFuSignedNandUnaryRowsProgram_length]
        exact vertex.isLt)).filter (fun id =>
          decide (id < 2 * g.edges.length + index.val)) := by
    rw [hlastUnary, List.filter_append]
    have hall : before.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val)) =
          before := by
      apply List.filter_eq_self.mpr
      intro id hid
      have hpair :
          (before ++ [2 * g.edges.length + index.val]).Pairwise
            (· < ·) := by
        rw [← hlastUnary]
        exact (caiFuSignedNandUnaryRowsProgram_sorted
          g vertex).pairwise
      have hdrop : id ∈
          (before ++ [2 * g.edges.length + index.val]).dropLast := by
        simpa using hid
      have hlt := hpair.rel_dropLast_getLast hdrop
      have hlt' : id < 2 * g.edges.length + index.val := by
        simpa only [List.getLast_append_singleton] using hlt
      exact decide_eq_true hlt'
    simp [hall]
  rw [← hbefore, hlastUnary]
  simp only [List.append_assoc]

/-- The last physical port of a nonempty cyclic row turns to its
first port, read solely from the public numeric port list. -/
private theorem row_nextPort_final_numeric
    {edges : ℕ} (row : Row edges)
    (last : Fin edges) (first : ℕ)
    (hlast : (row.ports.map Fin.val).getLast? = some last.val)
    (hfirst : (row.ports.map Fin.val).head? = some first) :
    ∃ port : Fin row.ports.length,
      ((row.ports.get port).val = last.val) ∧
      ((row.nextPort port).val = first) := by
  have hlastFin : row.ports.getLast? = some last := by
    have h := hlast
    rw [List.getLast?_map] at h
    cases hopt : row.ports.getLast? with
    | none => simp [hopt] at h
    | some value =>
        have hval : value.val = last.val := by
          simpa only [hopt, Option.map_some,
            Option.some.injEq] using h
        exact congrArg some (Fin.ext hval)
  have hfirstFin : ∃ value : Fin edges,
      row.ports.head? = some value ∧ value.val = first := by
    have h := hfirst
    rw [List.head?_map] at h
    cases hopt : row.ports.head? with
    | none => simp [hopt] at h
    | some value =>
        refine ⟨value, rfl, ?_⟩
        simpa only [hopt, Option.map_some,
          Option.some.injEq] using h
  obtain ⟨firstFin, hfirstPort, hfirstVal⟩ := hfirstFin
  have hpositive : 0 < row.ports.length := by
    cases hrow : row.ports with
    | nil => simp [hrow] at hlastFin
    | cons _ _ => simp
  let port : Fin row.ports.length :=
    ⟨row.ports.length - 1, by omega⟩
  have hcurrent : row.ports.get port = last := by
    have hnotnil : row.ports ≠ [] := by
      intro hnil
      simp [hnil] at hpositive
    have hlastGet := List.getLast?_eq_getLast_of_ne_nil
      hnotnil
    rw [hlastFin] at hlastGet
    have hgetLast : row.ports.getLast hnotnil = last :=
      Option.some.inj hlastGet.symm
    have hget := List.getLast_eq_getElem hnotnil
    simpa only [port, List.get_eq_getElem] using
      hget.symm.trans hgetLast
  have hnextIndex :
      (port.val + 1) % row.ports.length = 0 := by
    change (row.ports.length - 1 + 1) % row.ports.length = 0
    have hsum : row.ports.length - 1 + 1 =
        row.ports.length := by omega
    rw [hsum, Nat.mod_self]
  have hfirstGet :
      row.ports.get (⟨0, hpositive⟩ : Fin row.ports.length) =
        firstFin := by
    have hfirstOpt : row.ports[0]? = some firstFin := by
      simpa only [List.head?_eq_getElem?] using hfirstPort
    rw [List.getElem?_eq_getElem hpositive] at hfirstOpt
    exact Option.some.inj hfirstOpt
  refine ⟨port, congrArg Fin.val hcurrent, ?_⟩
  change (row.ports.get
    ⟨(port.val + 1) % row.ports.length, by
      exact Nat.mod_lt _ hpositive⟩).val = first
  have hportNext :
      (⟨(port.val + 1) % row.ports.length, by
        exact Nat.mod_lt _ hpositive⟩ : Fin row.ports.length) =
          ⟨0, hpositive⟩ := Fin.ext hnextIndex
  rw [hportNext]
  exact congrArg Fin.val hfirstGet |>.trans hfirstVal

/-- In the public printed map, a last unary at its variable turns to
that variable row's first port. The first port may itself be this
unary when the variable has no earlier incidence. -/
theorem caiFuSignedNandCandidateMap_finalUnary
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (hlast : ∀ later : Fin input.val.unaries.length,
      index.val < later.val →
        input.val.unaries[later.val].1 ≠
          input.val.unaries[index.val].1)
    (first : ℕ)
    (hfirst :
      ((caiFuSignedNandPlanarCandidateRows input.val)[
        (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).isLt)).head? =
        some first) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * input.val.edges.length + index.val)]? =
      some (2 * first) := by
  let g := input.val
  let raw := caiFuSignedNandCandidateRawCode palette input
  let vertex := caiFuSignedNandUnaryVertex g input.property.1 index
  have hrows := caiFuSignedNandCandidateRawCode_leftRows
    palette input
  have hrowLength : raw.left.length = g.vertices := by
    have h := congrArg List.length hrows
    simpa [raw, g] using h
  let row : Fin raw.left.length :=
    ⟨vertex.val, by rw [hrowLength]; exact vertex.isLt⟩
  have hrowNumeric :
      (raw.left.get row).ports.map Fin.val =
        (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
          rw [caiFuSignedNandPlanarCandidateRows_length]
          exact vertex.isLt) := by
    have h := congrArg (fun rows : List (List ℕ) =>
      rows[vertex.val]?) hrows
    have hleft : vertex.val <
        (raw.left.map (fun current => current.ports.map Fin.val)).length := by
      simp [hrowLength, vertex.isLt]
    have hright : vertex.val <
        (caiFuSignedNandPlanarCandidateRows g).length := by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt
    rw [List.getElem?_eq_getElem hleft,
      List.getElem?_eq_getElem hright] at h
    simpa only [List.getElem_map, Option.some.injEq,
      row, List.get_eq_getElem] using h
  have hrowFinal := caiFuSignedNandCandidateRow_finalUnary
    g input.property.1 index hlast
  have hlastNum :
      ((raw.left.get row).ports.map Fin.val).getLast? =
        some (2 * g.edges.length + index.val) := by
    rw [hrowNumeric, hrowFinal]
    simp
  have hfirstNum :
      ((raw.left.get row).ports.map Fin.val).head? =
        some first := by
    rw [hrowNumeric]
    exact hfirst
  have hedgeCount : raw.edgeCount =
      2 * g.edges.length + g.unaries.length :=
    caiFuSignedNandCandidateRawCode_edgeCount palette input
  let newEdge : Fin raw.edgeCount :=
    ⟨2 * g.edges.length + index.val, by
      rw [hedgeCount]
      change 2 * input.val.edges.length + index.val <
        2 * input.val.edges.length + input.val.unaries.length
      omega⟩
  obtain ⟨port, hcurrent, hnext⟩ :=
    row_nextPort_final_numeric (raw.left.get row)
      newEdge first hlastNum hfirstNum
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  have hrotation := markerMapNumericTables_toMapCode_left_port
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright) row port
  rw [hcurrent, hnext] at hrotation
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  simpa only [newEdge, g] using hrotation

end SymPlGH.Bridge
