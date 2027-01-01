module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandBinaryBaseCycle

/-!
# Last-to-first rotation after each signed-NAND unary prefix

The source printer appends each unary port at its variable. The marker
schedule either creates a singleton rotation or inserts that port after
the previous last port. At every prefix the resulting numeric map sends
the current last port of a nonempty variable row to its first port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity
open SymPlGH.GHStatement

noncomputable section

/-- The ports already printed at one variable after `count` unary
occurrences, in their exact cyclic row order. -/
def caiFuSignedNandCandidatePrefixRow
    (g : MixedCode) (vertex : Fin g.vertices) (count : ℕ) : List ℕ :=
  ((caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt)).filter
      (fun id => decide (id < 2 * g.edges.length + count))

/-- The prefix row with no unaries is the left-right edge row. -/
theorem caiFuSignedNandCandidatePrefixRow_zero
    (g : MixedCode) (hg : g.Valid 1 1)
    (vertex : Fin g.vertices) :
    caiFuSignedNandCandidatePrefixRow g vertex 0 =
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) := by
  simp only [caiFuSignedNandCandidatePrefixRow, Nat.add_zero]
  rw [caiFuSignedNandPlanarCandidateRows_get, List.filter_append]
  have hbinary :
      ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)).filter
          (fun id => decide (id < 2 * g.edges.length)) =
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) := by
    apply List.filter_eq_self.mpr
    intro id hmem
    exact decide_eq_true
      (caiFuSignedNandLREdgeRows_id_lt g hg vertex id hmem)
  have hunary :
      ((caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
        rw [caiFuSignedNandUnaryRowsProgram_length]
        exact vertex.isLt)).filter
          (fun id => decide (id < 2 * g.edges.length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro id hmem
    have hlarge :=
      (caiFuSignedNandUnaryRowsProgram_mem g vertex id).mp hmem |>.1
    simp [show ¬ id < 2 * g.edges.length by omega]
  rw [hbinary, hunary]
  simp

/-- The prefix row with one more unary extends the previous one. -/
theorem caiFuSignedNandCandidatePrefixRow_succ
    (g : MixedCode) (hg : g.Valid 1 1)
    (vertex : Fin g.vertices)
    (index : Fin g.unaries.length) :
    caiFuSignedNandCandidatePrefixRow g vertex (index.val + 1) =
      caiFuSignedNandCandidatePrefixRow g vertex index.val ++
        if g.unaries[index.val].1 = vertex.val then
          [2 * g.edges.length + index.val] else [] := by
  simpa only [caiFuSignedNandCandidatePrefixRow, Nat.add_assoc] using
    caiFuSignedNandCandidateRow_prefix_succ g hg vertex index

/-- The certified marker map after a source unary prefix. -/
def caiFuSignedNandPrefixMap
    (input : CaiFuSignedNandPlanarSource) (count : ℕ) : MapCode :=
  (caiFuSignedNandUnaryLeafSchedule
    input.val input.property.1).build count
      (binaryLRComputedIncidenceMap input.val input.property.1)

/-- The prefix map with `count` unaries has `4 * edges + 2 * count` darts. -/
theorem caiFuSignedNandPrefixMap_dartCount
    (input : CaiFuSignedNandPlanarSource) (count : ℕ) :
    (caiFuSignedNandPrefixMap input count).dartCount =
      4 * input.val.edges.length + 2 * count := by
  unfold caiFuSignedNandPrefixMap
  rw [MapCode.MarkerLeafSchedule.build_dartCount,
    binaryLRComputedIncidenceMap_dartCount]

/-- Every prefix map is planar. -/
theorem caiFuSignedNandPrefixMap_isPlanar
    (input : CaiFuSignedNandPlanarSource) (count : ℕ) :
    (caiFuSignedNandPrefixMap input count).IsPlanar := by
  unfold caiFuSignedNandPrefixMap
  exact MapCode.MarkerLeafSchedule.build_isPlanar _ _ _
    (binaryLRComputedIncidenceMap_isPlanar
      input.val input.property)

/-- An isolated unary adds a disjoint component to the prefix map. -/
theorem caiFuSignedNandPrefixMap_step_isolated
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = none) :
    caiFuSignedNandPrefixMap input (index.val + 1) =
      (caiFuSignedNandPrefixMap input index.val).disjointSum
        MapCode.markerEdgeMap := by
  let g := input.val
  let hg := input.property.1
  let base := binaryLRComputedIncidenceMap g hg
  have hcontrol := caiFuSignedNandUnaryLeafSchedule_isolated
    g hg base index hsite
  simp only [caiFuSignedNandPrefixMap,
    MapCode.MarkerLeafSchedule.build]
  rw [hcontrol]

/-- An attached unary splices a leaf into the prefix map at a dart. -/
theorem caiFuSignedNandPrefixMap_step_attached
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = some site) :
    ∃ dart : Fin (caiFuSignedNandPrefixMap input index.val).dartCount,
      dart.val = 2 * site ∧
      caiFuSignedNandPrefixMap input (index.val + 1) =
        (caiFuSignedNandPrefixMap input index.val).attachMarkerLeaf
          dart := by
  let g := input.val
  let hg := input.property.1
  let base := binaryLRComputedIncidenceMap g hg
  have hcontrol := caiFuSignedNandUnaryLeafSchedule_selected
    g hg base (binaryLRComputedIncidenceMap_dartCount g hg)
      index site hsite
  refine ⟨⟨2 * site, by
    have hsmall : site <
        2 * input.val.edges.length + index.val :=
      (caiFuSignedNandUnaryLeafSite_source
        g hg index site hsite).1
    rw [caiFuSignedNandPrefixMap_dartCount]
    omega⟩, rfl, ?_⟩
  simp only [caiFuSignedNandPrefixMap,
    MapCode.MarkerLeafSchedule.build]
  rw [hcontrol]

/-- At every source prefix, the physical rotation closes each
nonempty variable row from its last printed port to its first. -/
theorem caiFuSignedNandPrefixMap_lastToFirst
    (input : CaiFuSignedNandPlanarSource) :
    ∀ (count : ℕ), count ≤ input.val.unaries.length →
      ∀ (vertex : Fin input.val.vertices) (site first : ℕ),
        (caiFuSignedNandCandidatePrefixRow
          input.val vertex count).getLast? = some site →
        (caiFuSignedNandCandidatePrefixRow
          input.val vertex count).head? = some first →
        (markerMapNumericTables
          (caiFuSignedNandPrefixMap input count)).1[2 * site]? =
            some (2 * first) := by
  intro count
  induction count with
  | zero =>
      intro _ vertex site first hlast hfirst
      rw [caiFuSignedNandCandidatePrefixRow_zero
        input.val input.property.1 vertex] at hlast hfirst
      simpa only [caiFuSignedNandPrefixMap,
        MapCode.MarkerLeafSchedule.build] using
        caiFuSignedNandBinaryBase_lastToFirst
          input.val input.property.1 vertex site first hlast hfirst
  | succ count ih =>
      intro hcount vertex site first hlast hfirst
      let g := input.val
      let hg := input.property.1
      have hindex : count < input.val.unaries.length := by omega
      let index : Fin g.unaries.length := ⟨count, hindex⟩
      have hcountOld : count ≤ g.unaries.length := index.isLt.le
      let oldRow := caiFuSignedNandCandidatePrefixRow g vertex count
      have hrow := caiFuSignedNandCandidatePrefixRow_succ
        g hg vertex index
      change caiFuSignedNandCandidatePrefixRow g vertex
        (count + 1) = oldRow ++
          (if g.unaries[count].1 = vertex.val then
            [2 * g.edges.length + count] else []) at hrow
      by_cases hsame : g.unaries[count].1 = vertex.val
      · simp only [hsame, ↓reduceIte] at hrow
        by_cases hnil : oldRow = []
        · have hvertex : caiFuSignedNandUnaryVertex g hg index =
              vertex := Fin.ext hsame
          have hsite0 : caiFuSignedNandUnaryLeafSite
              g hg index = none := by
            change (caiFuSignedNandCandidatePrefixRow
              g (caiFuSignedNandUnaryVertex g hg index)
                count).getLast? = none
            rw [hvertex]
            change oldRow.getLast? = none
            rw [hnil]
            rfl
          rw [hrow, hnil] at hlast hfirst
          simp only [List.nil_append, List.getLast?_singleton,
            List.head?_singleton, Option.some.injEq] at hlast hfirst
          have hsiteEq : site = 2 * g.edges.length + count := hlast.symm
          have hfirstEq : first = 2 * g.edges.length + count := hfirst.symm
          rw [hsiteEq, hfirstEq,
            caiFuSignedNandPrefixMap_step_isolated input index hsite0]
          have hstep := markerLeafNumericStepProgram_isolated
            (caiFuSignedNandPrefixMap input count) 0
          have hnear := markerLeafNumericStep_isolatedNear
            (markerMapNumericTables
              (caiFuSignedNandPrefixMap input count)) 0
          have hlen :
              (markerMapNumericTables
                (caiFuSignedNandPrefixMap input count)).1.length =
                  2 * (2 * g.edges.length + count) := by
            simp only [markerMapNumericTables, List.length_ofFn,
              caiFuSignedNandPrefixMap_dartCount]
            dsimp only [g]
            omega
          rw [hlen] at hnear
          exact (congrArg
            (fun tables : List ℕ × List ℕ =>
              tables.1[2 * (2 * g.edges.length + count)]?)
                hstep.symm).trans hnear
        · let oldSite := oldRow.getLast hnil
          have hlastOld : oldRow.getLast? = some oldSite :=
            List.getLast?_eq_some_getLast hnil
          have hvertex : caiFuSignedNandUnaryVertex g hg index =
              vertex := Fin.ext hsame
          have hsiteOld : caiFuSignedNandUnaryLeafSite
              g hg index = some oldSite := by
            change (caiFuSignedNandCandidatePrefixRow
              g (caiFuSignedNandUnaryVertex g hg index)
                count).getLast? = some oldSite
            rw [hvertex]
            exact hlastOld
          have hfirstOld : oldRow.head? = some first := by
            rw [hrow, List.head?_append_of_ne_nil oldRow hnil]
              at hfirst
            exact hfirst
          have hsiteEq : site = 2 * g.edges.length + count := by
            rw [hrow, List.getLast?_append_of_ne_nil oldRow
              (by simp)] at hlast
            simpa using hlast.symm
          have hprev := ih hcountOld vertex oldSite first
            hlastOld hfirstOld
          obtain ⟨dart, hval, hmap⟩ :=
            caiFuSignedNandPrefixMap_step_attached
              input index oldSite hsiteOld
          have hstep := markerLeafNumericStepProgram_attached
            (caiFuSignedNandPrefixMap input count)
              (caiFuSignedNandPrefixMap_isPlanar input count).1 dart
          have hbound : dart.val <
              (markerMapNumericTables
                (caiFuSignedNandPrefixMap input count)).1.length := by
            simpa only [markerMapNumericTables, List.length_ofFn]
              using dart.isLt
          have hnear := markerLeafNumericStep_newNear
            (markerMapNumericTables
              (caiFuSignedNandPrefixMap input count))
              dart.val hbound
          have hlen :
              (markerMapNumericTables
                (caiFuSignedNandPrefixMap input count)).1.length =
                  2 * (2 * g.edges.length + count) := by
            simp only [markerMapNumericTables, List.length_ofFn,
              caiFuSignedNandPrefixMap_dartCount]
            dsimp only [g]
            omega
          rw [hlen] at hnear
          rw [hsiteEq, hmap]
          calc
            (markerMapNumericTables
              ((caiFuSignedNandPrefixMap input count).attachMarkerLeaf
                dart)).1[2 * (2 * g.edges.length + count)]? =
              (markerLeafNumericStepProgram.run
                ((true, dart.val), markerMapNumericTables
                  (caiFuSignedNandPrefixMap input count))).1[
                    2 * (2 * g.edges.length + count)]? :=
              congrArg (fun tables : List ℕ × List ℕ =>
                tables.1[2 * (2 * g.edges.length + count)]?) hstep.symm
            _ = (markerMapNumericTables
                (caiFuSignedNandPrefixMap input count)).1[dart.val]? :=
              hnear
            _ = some (2 * first) := by rw [hval]; exact hprev
      · simp only [hsame, ↓reduceIte, List.append_nil] at hrow
        rw [hrow] at hlast hfirst
        have hprev := ih hcountOld vertex site first hlast hfirst
        have hlastMem : site ∈ oldRow.getLast? := by
          rw [hlast]
          simp
        obtain ⟨hnonempty, hlastValue⟩ :=
          List.mem_getLast?_eq_getLast hlastMem
        have hmemOld : site ∈ oldRow := by
          rw [hlastValue]
          exact List.getLast_mem hnonempty
        have hmemCandidate : site ∈
            (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
              rw [caiFuSignedNandPlanarCandidateRows_length]
              exact vertex.isLt) :=
          (List.mem_filter.mp hmemOld).1
        have hscope :=
          caiFuSignedNandPlanarCandidateRows_scopeAt
            g hg vertex site hmemCandidate
        have hsmall : site < 2 * g.edges.length + count :=
          of_decide_eq_true (List.mem_filter.mp hmemOld).2
        let oldMap := caiFuSignedNandPrefixMap input count
        let tables := markerMapNumericTables oldMap
        have hbound : 2 * site < tables.1.length := by
          simp only [tables, markerMapNumericTables,
            List.length_ofFn, oldMap,
            caiFuSignedNandPrefixMap_dartCount]
          dsimp only [g] at hsmall ⊢
          omega
        cases hselected : caiFuSignedNandUnaryLeafSite
            g hg index with
        | none =>
            have hmap := caiFuSignedNandPrefixMap_step_isolated
              input index hselected
            have hstep := markerLeafNumericStepProgram_isolated
              oldMap 0
            have hkeep := markerLeafNumericStep_oldOther
              tables (false, 0) (2 * site) hbound (Or.inl rfl)
            rw [hmap]
            exact ((congrArg (fun pair : List ℕ × List ℕ =>
              pair.1[2 * site]?) hstep.symm).trans hkeep).trans hprev

        | some selected =>
            have hsource := (caiFuSignedNandUnaryLeafSite_source
              g hg index selected hselected).2
            have hne : site ≠ selected := by
              intro heq
              rw [heq] at hscope
              have hvertexVal : vertex.val =
                  (caiFuSignedNandUnaryVertex g hg index).val :=
                Option.some.inj (hscope.symm.trans hsource)
              exact hsame hvertexVal.symm
            obtain ⟨dart, hval, hmap⟩ :=
              caiFuSignedNandPrefixMap_step_attached
                input index selected hselected
            have hstep := markerLeafNumericStepProgram_attached
              oldMap (caiFuSignedNandPrefixMap_isPlanar
                input count).1 dart
            have havoid : (true, dart.val).1 = false ∨
                (true, dart.val).2 ≠ 2 * site := by
              right
              rw [hval]
              omega
            have hkeep := markerLeafNumericStep_oldOther
              tables (true, dart.val) (2 * site) hbound havoid
            rw [hmap]
            exact ((congrArg (fun pair : List ℕ × List ℕ =>
              pair.1[2 * site]?) hstep.symm).trans hkeep).trans hprev

/-- The source-facing form uses the literal filtered candidate row,
with no abstract prefix-row interface in its hypotheses. -/
theorem caiFuSignedNandCandidateRow_prefix_lastToFirst
    (input : CaiFuSignedNandPlanarSource)
    (count : ℕ) (hcount : count ≤ input.val.unaries.length)
    (vertex : Fin input.val.vertices) (site first : ℕ)
    (hlast :
      (((caiFuSignedNandPlanarCandidateRows input.val)[vertex.val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact vertex.isLt)).filter
          (fun id => decide
            (id < 2 * input.val.edges.length + count))).getLast? =
        some site)
    (hfirst :
      (((caiFuSignedNandPlanarCandidateRows input.val)[vertex.val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact vertex.isLt)).filter
          (fun id => decide
            (id < 2 * input.val.edges.length + count))).head? =
        some first) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build count
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * site]? =
      some (2 * first) := by
  exact caiFuSignedNandPrefixMap_lastToFirst input count hcount
    vertex site first hlast hfirst

end

end SymPlGH.Bridge
