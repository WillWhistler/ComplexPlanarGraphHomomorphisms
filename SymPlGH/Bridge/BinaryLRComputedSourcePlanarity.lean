module

public import SymPlGH.Bridge.BinaryLRSubdivisionPlanarity
public import SymPlGH.Problem.ComputedRotationComponents
public import SymPlGH.Source.Map.MapRelabel
public import Mathlib.Tactic

/-!
# Numbered binary LR incidence map

The source LR rotation is relabelled by the CSP's binary scope-port IDs:
the first endpoint is `2e`, the second is `2e+1`. Binary subdivision then
puts the source-vertex ports on even map darts and the two-port constraint
side on odd map darts. The result is a planar numeric comparison target for
the signed-NAND incidence RawCode.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly
open SymPlGH.Medial

noncomputable section

/-- The typed LR dart's flattened CSP binary scope ID. The Boolean side
is reversed because PlanarHom numbers `false` first, whereas the CSP
writer numbers its first endpoint (`true`) first. -/
def binaryLRScopeIndexEquiv (edgeCount : ℕ) :
    PlanarHom.MultiGraph.Medial.Dart (Fin edgeCount) ≃
      Fin (2 * edgeCount) :=
  (reversePerm (Fin edgeCount)).trans
    (dartIndexEquiv edgeCount)

/-- The scope-port number of a dart on edge `e` is `2e` for the first endpoint and `2e + 1` for the
    second. -/
@[simp] theorem binaryLRScopeIndexEquiv_val
    (edgeCount : ℕ)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin edgeCount)) :
    (binaryLRScopeIndexEquiv edgeCount dart).val =
      2 * dart.1.val + if dart.2 then 0 else 1 := by
  cases dart with
  | mk edge side =>
      cases side <;>
        simp [binaryLRScopeIndexEquiv, reversePerm, dartIndex]

/-- Relabel the computed source map from PlanarHom's dart indices to the
actual right-major CSP binary scope IDs. -/
def binaryLRSourceReindex
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Fin (computedRotationMap g hg).dartCount ≃
      Fin (2 * g.edges.length) :=
  (dartIndexEquiv g.edges.length).symm.trans
    (binaryLRScopeIndexEquiv g.edges.length)

/-- The numbered incidence map of a valid binary left-right code. -/
def binaryLRSourceMap
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) : MapCode :=
  (computedRotationMap g hg).relabel (2 * g.edges.length)
    (binaryLRSourceReindex g hg)

/-- The computed binary left-right source map is well formed. -/
theorem binaryLRSourceMap_wellFormed
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (binaryLRSourceMap g hg).WellFormed :=
  (computedRotationMap g hg).relabel_wellFormed
    (2 * g.edges.length)
    (binaryLRSourceReindex g hg)
    (computedRotationMap_wellFormed g hg)

/-- The source map of a planar valid mixed code is planar. -/
theorem binaryLRSourceMap_isPlanar
    (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut) :
    (binaryLRSourceMap g hp.1).IsPlanar :=
  ((computedRotationMap g hp.1).relabelIsomorphism
    (2 * g.edges.length)
    (binaryLRSourceReindex g hp.1)).isPlanar_iff.mp
      (computedRotationMap_isPlanar g hp)

/-- The source map has two darts per edge. -/
@[simp] theorem binaryLRSourceMap_dartCount
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (binaryLRSourceMap g hg).dartCount = 2 * g.edges.length := rfl

section ScopeReadout

set_option maxHeartbeats 300000 in
/-- The numeric source rotation is the typed LR successor under the
literal flattened binary port numbering. -/
theorem binaryLRSourceMap_rotation_scope
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) :
    (binaryLRSourceMap g hg).rotation
      (binaryLRScopeIndexEquiv g.edges.length dart) =
        binaryLRScopeIndexEquiv g.edges.length
          (computedRotation g hg dart) := by
  let reindex := binaryLRSourceReindex g hg
  have hindex (point : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
      reindex (dartIndexEquiv g.edges.length point) =
        binaryLRScopeIndexEquiv g.edges.length point := by
    change binaryLRScopeIndexEquiv g.edges.length
      ((dartIndexEquiv g.edges.length).symm
        (dartIndexEquiv g.edges.length point)) = _
    rw [Equiv.symm_apply_apply]
  have hrel := ((computedRotationMap g hg).relabelIsomorphism
    (2 * g.edges.length) reindex).rotation_commutes
      (dartIndexEquiv g.edges.length dart)
  have hrel' :
      (binaryLRSourceMap g hg).rotation
          (reindex (dartIndexEquiv g.edges.length dart)) =
        reindex ((computedRotationMap g hg).rotation
          (dartIndexEquiv g.edges.length dart)) := by
    exact hrel.symm
  have hsource := congrArg reindex
    (computedRotationMap_rotation_apply g hg dart)
  exact (congrArg (binaryLRSourceMap g hg).rotation
    (hindex dart).symm).trans
      (hrel'.trans (hsource.trans (hindex _)))

/-- The numeric source edge flip pairs `2e` with `2e+1`. -/
theorem binaryLRSourceMap_pairing_scope
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) :
    (binaryLRSourceMap g hg).pairing
      (binaryLRScopeIndexEquiv g.edges.length dart) =
        binaryLRScopeIndexEquiv g.edges.length
          (reversePerm (Fin g.edges.length) dart) := by
  let reindex := binaryLRSourceReindex g hg
  have hindex (point : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
      reindex (dartIndexEquiv g.edges.length point) =
        binaryLRScopeIndexEquiv g.edges.length point := by
    change binaryLRScopeIndexEquiv g.edges.length
      ((dartIndexEquiv g.edges.length).symm
        (dartIndexEquiv g.edges.length point)) = _
    rw [Equiv.symm_apply_apply]
  have hrel := ((computedRotationMap g hg).relabelIsomorphism
    (2 * g.edges.length) reindex).pairing_commutes
      (dartIndexEquiv g.edges.length dart)
  have hrel' :
      (binaryLRSourceMap g hg).pairing
          (reindex (dartIndexEquiv g.edges.length dart)) =
        reindex ((computedRotationMap g hg).pairing
          (dartIndexEquiv g.edges.length dart)) := by
    exact hrel.symm
  have hsource := congrArg reindex
    (computedRotationMap_pairing_apply g hg dart)
  exact (congrArg (binaryLRSourceMap g hg).pairing
    (hindex dart).symm).trans
      (hrel'.trans (hsource.trans (hindex _)))

end ScopeReadout

/-- The concrete binary incidence map has `2|E|` incidence edges,
`4|E|` map darts, and is planar for every planar mixed source. -/
def binaryLRComputedIncidenceMap
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) : MapCode :=
  binaryLRSubdivisionNumericMap
    (binaryLRSourceMap g hg)
    (binaryLRSourceMap_wellFormed g hg)

/-- The computed binary LR incidence map of a planar valid code is planar. -/
theorem binaryLRComputedIncidenceMap_isPlanar
    (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut) :
    (binaryLRComputedIncidenceMap g hp.1).IsPlanar :=
  binaryLRSubdivisionNumericMap_isPlanar
    (binaryLRSourceMap g hp.1)
    (binaryLRSourceMap_isPlanar g hp)

/-- The computed binary LR incidence map has four darts per edge. -/
@[simp] theorem binaryLRComputedIncidenceMap_dartCount
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (binaryLRComputedIncidenceMap g hg).dartCount =
      4 * g.edges.length := by
  change (binaryLRSourceMap g hg).dartCount * 2 = _
  rw [binaryLRSourceMap_dartCount]
  omega

/-- The even map dart for one typed source occurrence is numbered by
twice its flattened CSP scope-entry ID. -/
def binaryLRComputedEvenDart
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    Fin (binaryLRComputedIncidenceMap g hg).dartCount :=
  binaryLRSubdivisionEvenDart (binaryLRSourceMap g hg)
    (binaryLRScopeIndexEquiv g.edges.length dart)

/-- The odd map dart lies on the binary constraint side of that same
physical incidence edge. -/
def binaryLRComputedOddDart
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    Fin (binaryLRComputedIncidenceMap g hg).dartCount :=
  binaryLRSubdivisionOddDart (binaryLRSourceMap g hg)
    (binaryLRScopeIndexEquiv g.edges.length dart)

/-- The even dart of the computed incidence map attached to the medial dart of edge `e` has number
    `2 (2e)` for the first endpoint and `2 (2e + 1)` for the second. -/
@[simp] theorem binaryLRComputedEvenDart_val
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (binaryLRComputedEvenDart g hg dart).val =
      2 * (2 * dart.1.val + if dart.2 then 0 else 1) := by
  calc
    (binaryLRComputedEvenDart g hg dart).val =
        2 * (binaryLRScopeIndexEquiv g.edges.length dart).val :=
      binaryLRSubdivisionEvenDart_val _ _
    _ = _ := by rw [binaryLRScopeIndexEquiv_val]

/-- The computed odd dart of a medial dart `(e, s)` has value `2 * (2 * e + (0 if s else 1)) + 1`. -/
@[simp] theorem binaryLRComputedOddDart_val
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (binaryLRComputedOddDart g hg dart).val =
      2 * (2 * dart.1.val + if dart.2 then 0 else 1) + 1 := by
  calc
    (binaryLRComputedOddDart g hg dart).val =
        2 * (binaryLRScopeIndexEquiv g.edges.length dart).val + 1 :=
      binaryLRSubdivisionOddDart_val _ _
    _ = _ := by rw [binaryLRScopeIndexEquiv_val]

/-- Exact even successor in the numbered binary incidence map. -/
theorem binaryLRComputedIncidenceMap_evenRotation
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (binaryLRComputedIncidenceMap g hg).rotation
      (binaryLRComputedEvenDart g hg dart) =
        binaryLRComputedEvenDart g hg
          (computedRotation g hg dart) := by
  exact (binaryLRSubdivisionNumericMap_evenRotation
    (binaryLRSourceMap g hg)
    (binaryLRSourceMap_wellFormed g hg)
    (binaryLRScopeIndexEquiv g.edges.length dart)).trans
      (congrArg (binaryLRSubdivisionEvenDart
        (binaryLRSourceMap g hg))
        (binaryLRSourceMap_rotation_scope g hg dart))

/-- Exact odd successor swaps the two scope ports of the same binary
constraint occurrence. -/
theorem binaryLRComputedIncidenceMap_oddRotation
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (binaryLRComputedIncidenceMap g hg).rotation
      (binaryLRComputedOddDart g hg dart) =
        binaryLRComputedOddDart g hg
          (reversePerm (Fin g.edges.length) dart) := by
  exact (binaryLRSubdivisionNumericMap_oddRotation
    (binaryLRSourceMap g hg)
    (binaryLRSourceMap_wellFormed g hg)
    (binaryLRScopeIndexEquiv g.edges.length dart)).trans
      (congrArg (binaryLRSubdivisionOddDart
        (binaryLRSourceMap g hg))
        (binaryLRSourceMap_pairing_scope g hg dart))

end
end SymPlGH.Bridge
