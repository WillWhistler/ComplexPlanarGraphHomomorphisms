module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandBinaryRowSuccessor
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandFinalNearFold

/-!
# Last-to-first rotation in the signed-NAND binary LR base

At every nonempty source variable row, the computed LR permutation
turns the last binary scope port to the first. The theorem reads this
fact in the exact public even-dart numbering used by unary surgery.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityRotationCode
open PlanarHom.PlanarityLRRealization
open SymPlGH.Medial

/-- The binary LR incidence map's even rotation at a variable row's
last public scope port is exactly the first public port of that row. -/
theorem caiFuSignedNandBinaryBase_lastToFirst
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) (site first : ℕ)
    (hlast :
      ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)).getLast? = some site)
    (hfirst :
      ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)).head? = some first) :
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap g hg)).1[2 * site]? =
        some (2 * first) := by
  let row := (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
    rw [caiFuSignedNandLREdgeRows_length]
    exact vertex.isLt)
  have hlastMem : site ∈ row.getLast? := by
    rw [hlast]
    simp
  obtain ⟨hnonempty, hlastValue⟩ :=
    List.mem_getLast?_eq_getLast hlastMem
  have hmem : site ∈ row := by
    rw [hlastValue]
    exact List.getLast_mem hnonempty
  have hsmall := caiFuSignedNandLREdgeRows_id_lt
    g hg vertex site hmem
  obtain ⟨rawDart, hedge, hscopeRaw⟩ :=
    caiFuSignedNand_binaryID_dart g site hsmall
  let dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length) :=
    (⟨rawDart.1, hedge⟩, rawDart.2)
  have hscope :
      (binaryLRScopeIndexEquiv g.edges.length dart).val =
        site := by
    simpa only [binaryLRScopeIndexEquiv_val,
      caiFuSignedNandDartScopeID, dart] using hscopeRaw
  have hrawMem : rawDart ∈
      directRow g (decideAligned g).2 vertex.val := by
    have hrow : row =
        (directRow g (decideAligned g).2 vertex.val).map
          caiFuSignedNandDartScopeID := by
      simp [row, caiFuSignedNandLREdgeRows]
    rw [hrow] at hmem
    obtain ⟨other, hother, hvalue⟩ := List.mem_map.mp hmem
    have heq : other = rawDart :=
      caiFuSignedNandDartScopeID_injective
        (hvalue.trans hscopeRaw.symm)
    simpa only [heq] using hother
  have hhostRaw : host g rawDart = vertex.val :=
    (mem_directRow g hg (decideAligned g).2
      vertex.isLt rawDart).mp hrawMem |>.2
  have hvertex :
      ((g.toMultiGraph hg).dartPair dart).1 = vertex := by
    apply Fin.ext
    calc
      ((g.toMultiGraph hg).dartPair dart).1.val =
          host g (eraseDart dart) :=
        (eraseDart_host g hg dart).symm
      _ = host g rawDart := rfl
      _ = vertex.val := hhostRaw
  have hrowRotation :=
    caiFuSignedNandLREdgeRow_evenRotation_val
      g hg vertex dart hvertex
  rw [hscope] at hrowRotation
  have hform : row.formPerm site = first := by
    change row.head? = some first at hfirst
    cases hrow : row with
    | nil => cases hnonempty hrow
    | cons head tail =>
        have hhead : head = first := by
          rw [hrow] at hfirst
          exact Option.some.inj hfirst
        have hlast' :
            (head :: tail).getLast (List.cons_ne_nil head tail) =
              site := by
          simpa only [hrow] using hlastValue.symm
        rw [← hlast']
        simpa only [hhead] using
          List.formPerm_apply_getLast head tail
  have hindex : 2 * site <
      (binaryLRComputedIncidenceMap g hg).dartCount := by
    rw [binaryLRComputedIncidenceMap_dartCount]
    omega
  have hdart :
      (⟨2 * site, hindex⟩ :
        Fin (binaryLRComputedIncidenceMap g hg).dartCount) =
      binaryLRComputedEvenDart g hg dart := by
    apply Fin.ext
    rw [binaryLRComputedEvenDart_val]
    simpa only [binaryLRScopeIndexEquiv_val] using
      congrArg (2 * ·) hscope.symm
  have htable :
      (markerMapNumericTables
        (binaryLRComputedIncidenceMap g hg)).1[2 * site]? =
      some (((binaryLRComputedIncidenceMap g hg).rotation
        (⟨2 * site, hindex⟩ :
          Fin (binaryLRComputedIncidenceMap g hg).dartCount)).val) := by
    have hfour : 2 * site < 4 * g.edges.length := by
      simpa only [binaryLRComputedIncidenceMap_dartCount] using hindex
    simp [markerMapNumericTables, hfour]
  rw [hdart, hrowRotation, hform] at htable
  exact htable

end SymPlGH.Bridge
