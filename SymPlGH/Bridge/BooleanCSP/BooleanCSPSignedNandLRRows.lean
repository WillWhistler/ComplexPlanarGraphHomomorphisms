module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandScopeIDs
public import PlanarHom.PlanarityLRDirectMachines
public import PlanarHom.PlanarityLRRowIncidence
public import PlanarHom.LocalListRecode
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Polynomial-time planar LR order on signed-NAND binary ports

The deterministic LR algorithm returns one cyclic dart row per original
mixed vertex. A true dart is the first scope port of its edge and a
false dart is the second. The explicit map `2*edge + port` embeds that
order in the right-major CSP incidence IDs, retaining the two distinct
ports of a loop and every parallel edge occurrence.

Unary CSP leaves require their own source-paid insertion after this
binary rotation. This module states no planarity of the earlier flat
incidence code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityRotationCode
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRRawConstraints
open SymPlGH.GHStatement
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Literal first/second CSP port ID of a raw graph dart. -/
def caiFuSignedNandDartScopeID (dart : Dart) : ℕ :=
  2 * dart.1 + if dart.2 then 0 else 1

/-- Distinct darts of the signed-NAND graph receive distinct scope-port numbers. -/
theorem caiFuSignedNandDartScopeID_injective :
    Function.Injective caiFuSignedNandDartScopeID := by
  rintro ⟨first, firstSide⟩ ⟨second, secondSide⟩ h
  cases firstSide <;> cases secondSide <;>
    simp [caiFuSignedNandDartScopeID] at h ⊢ <;> omega

/-- The deterministic LR binary-only rows in the exact flattened CSP
scope numbering. This is a literal list algorithm, not an existential
embedding choice. -/
def caiFuSignedNandLREdgeRows (g : MixedCode) : List (List ℕ) :=
  ((List.range g.vertices).map
    (directRow g (decideAligned g).2)).map
      (fun row => row.map caiFuSignedNandDartScopeID)

/-- The published LR machines pay for every dart row and every
numeric port-ID conversion in standard polynomial time. -/
theorem caiFuSignedNandLREdgeRows_fp :
    FP MixedCode.encoding BitEncoding.nat.list.list
      caiFuSignedNandLREdgeRows := by
  let first :=
    PairProjectionMachines.fp_fst BitEncoding.nat BitEncoding.bool
  let side :=
    PairProjectionMachines.fp_snd BitEncoding.nat BitEncoding.bool
  let doubled : FP dartCode BitEncoding.nat
      (fun dart : Dart => 2 * dart.1) :=
    ((fp_const dartCode BitEncoding.nat 2).pair
      first).comp PlanarHom.BinaryArithmetic.fp_multiplication
  let offset : FP dartCode BitEncoding.nat
      (fun dart : Dart => if dart.2 then 0 else 1) :=
    (side.congr (by intro dart; cases dart.2 <;> rfl)).ite
      (fp_const dartCode BitEncoding.nat 0)
      (fp_const dartCode BitEncoding.nat 1)
  have hport : FP dartCode BitEncoding.nat
      caiFuSignedNandDartScopeID := by
    exact (doubled.pair offset).comp
      PlanarHom.BinaryArithmetic.fp_addition
  let hrow := PlanarHom.ListMapMachines.fp_map
    dartCode BitEncoding.nat
      caiFuSignedNandDartScopeID hport
  let hrows := PlanarHom.ListMapMachines.fp_map
    dartCode.list BitEncoding.nat.list
      (fun row => row.map caiFuSignedNandDartScopeID) hrow
  exact fp_decidedRows.comp hrows

/-- The PlanarHom FP theorem is materialized as a local costed TM2
program on the same mixed-code bits. -/
noncomputable def caiFuSignedNandLREdgeRowsProgram :
    Program MixedCode (List (List ℕ))
      MixedCode.encoding.toFinEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) := by
  let outer : Program MixedCode (List (List ℕ))
      MixedCode.encoding.toFinEncoding
      (listBitEncoding BitEncoding.nat.list.toFinEncoding) :=
    (caiFuSignedNandLREdgeRows_fp.comp
      (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat.list)).toLocalProgram
        (listBitEncoding BitEncoding.nat.list.toFinEncoding)
        (by intro _; rfl)
  let converted : Program MixedCode (List (List ℕ))
      MixedCode.encoding.toFinEncoding
      (listBitEncoding (listBitEncoding BitEncoding.nat.toFinEncoding)) :=
    (mapFramedList (PlanarHom.LocalListRecode.localProgram
      BitEncoding.nat)).comp outer
  have hpoly : PolytimeComputable MixedCode.encoding.toFinEncoding
      (listBitEncoding (listBitEncoding natBitEncoding))
      caiFuSignedNandLREdgeRows := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := caiFuSignedNandLREdgeRows)
      (raw := converted.polytime)
    · intro _; rfl
    · intro g
      have houter : outer.run g =
          caiFuSignedNandLREdgeRows g := by
        exact FP.toLocalProgram_run
          (listBitEncoding BitEncoding.nat.list.toFinEncoding)
          (caiFuSignedNandLREdgeRows_fp.comp
            (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat.list))
          (by intro _; rfl) g
      have hrun : converted.run g =
          caiFuSignedNandLREdgeRows g := by
        change (mapFramedList
          (PlanarHom.LocalListRecode.localProgram BitEncoding.nat)).run
            (outer.run g) = _
        rw [houter, mapFramedList_run]
        calc
          _ = (caiFuSignedNandLREdgeRows g).map id := by
            apply List.map_congr_left
            intro row _
            exact PlanarHom.LocalListRecode.localProgram_run
              BitEncoding.nat row
          _ = _ := by simp
      simp only [id_eq]
      rw [hrun]
      rfl
  exact Program.ofPolytime _ _ caiFuSignedNandLREdgeRows hpoly

/-- The edge rows program computes the left-right edge rows. -/
@[simp] theorem caiFuSignedNandLREdgeRowsProgram_run
    (g : MixedCode) :
    caiFuSignedNandLREdgeRowsProgram.run g =
      caiFuSignedNandLREdgeRows g := rfl

/-- The LR order has one row per declared mixed vertex, including
empty rows for isolated vertices. -/
@[simp] theorem caiFuSignedNandLREdgeRows_length
    (g : MixedCode) :
    (caiFuSignedNandLREdgeRows g).length = g.vertices := by
  simp [caiFuSignedNandLREdgeRows]

/-- Every LR numeric row has no repeated port ID. -/
theorem caiFuSignedNandLREdgeRows_nodup
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) :
    (caiFuSignedNandLREdgeRows g)[vertex.val].Nodup := by
  simp only [caiFuSignedNandLREdgeRows, List.getElem_map,
    List.getElem_map, List.getElem_range]
  exact (directRow_nodup g hg (decideAligned g).2
    vertex.isLt).map caiFuSignedNandDartScopeID_injective

/-- Every binary LR port in a vertex row names precisely a scope
entry of that vertex in the source CSP, including both ports of loops. -/
theorem caiFuSignedNandLREdgeRows_scopeAt
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) (id : ℕ)
    (hmem : id ∈ (caiFuSignedNandLREdgeRows g)[vertex.val]) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id]? =
      some vertex.val := by
  simp only [caiFuSignedNandLREdgeRows, List.getElem_map,
    List.getElem_map, List.getElem_range] at hmem
  obtain ⟨dart, hdart, rfl⟩ := List.mem_map.mp hmem
  have hhost := (mem_directRow g hg (decideAligned g).2
    vertex.isLt dart).mp hdart
  let edge : Fin g.edges.length := ⟨dart.1, hhost.1⟩
  have hedge : PlanarHom.PlanarityLRRawConstraints.edge g dart.1 =
      g.edges[edge.val] := by
    change g.edges[edge.val]?.getD (0, 0, 0) = g.edges[edge.val]
    rw [List.getElem?_eq_getElem edge.isLt]
    rfl
  cases hside : dart.2 with
  | false =>
      have hscope := caiFuSignedNand_edgeSecondScopeID g edge
      have hvalue : g.edges[edge.val].2.1 = vertex.val := by
        simpa [PlanarHom.PlanarityRotationCode.host, hside,
          hedge] using hhost.2
      simpa [caiFuSignedNandDartScopeID, hside,
        hvalue] using hscope
  | true =>
      have hscope := caiFuSignedNand_edgeFirstScopeID g edge
      have hvalue : g.edges[edge.val].1 = vertex.val := by
        simpa [PlanarHom.PlanarityRotationCode.host, hside,
          hedge] using hhost.2
      simpa [caiFuSignedNandDartScopeID, hside,
        hvalue] using hscope

end SymPlGH.Bridge
