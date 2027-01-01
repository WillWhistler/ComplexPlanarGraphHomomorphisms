module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourScalarPowerCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryHard
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree

/-!
# Paid circle-free representatives for four-port powers

The left binary parity corolla is a circle-free equality cap.
The named four-port transfer preserves the original ordered table. A
fixed one-row substitution pays all occurrences of its new label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

/-- A named right table is represented by a circle-free corolla. -/
theorem CaiFuNamedRightTableResource.boundary_circles
    {K : Type} [Field K] {palette : Palette K 2} {n : ℕ}
    {table : (Fin n → Fin 2) → K}
    (name : CaiFuNamedRightTableResource palette n table) :
    name.boundary.gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles true name.label n name.arityEq

/-- A named left parity gate is represented by a circle-free corolla. -/
theorem CaiFuEvenParityGateResource.boundary_circles
    {K : Type} [Field K] {palette : Palette K 2} {arity : ℕ}
    (gate : CaiFuEvenParityGateResource palette arity) :
    gate.boundary.gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles false gate.label (1 + arity) gate.arityEq

private def namedLeftCaps (P : Presentation 2) (caps : ActualEqualityCaps P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1) : ActualEqualityCaps P.palette where
  cap
    | false => binary.boundary
    | true => caps.cap true
  value side := by
    cases side
    · exact binary.binary_cap_table P.palette
    · exact caps.value true

/-- A paid four-port corolla and the given left binary parity row
supply the two circle-free boundaries for the transfer chain. -/
theorem caiFuFourSource_paidCircleFree
    (P : Presentation 2) (caps : ActualEqualityCaps P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) :
    let Q := P.extend [] [caiFuFourTableSignature source.sourceValue]
    ∃ (qCaps : ActualEqualityCaps Q.palette)
      (named : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false)),
      named.sourceValue = source.sourceValue ∧
      named.gadget.shape.circles = 0 ∧ (qCaps.cap false).gadget.shape.circles = 0 ∧
      Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let sig := caiFuFourTableSignature source.sourceValue
  let named := caiFuAppendedNamedRightTable P sig
  let qCaps := (namedLeftCaps P caps binary).extendRight sig
  have qCapCircles : (qCaps.cap false).gadget.shape.circles = 0 := binary.boundary_circles
  have sourceTable (word : Fin sig.arity → Fin 2) :
      source.sourceValue word = (1 : P.K) * sig.table word := (one_mul _).symm
  let removeSource := caiFuRightSignatureStructuredFiniteQuery P sig source 1 one_ne_zero sourceTable
  exact ⟨qCaps, named.boundary, funext named.boundary_table, named.boundary_circles, qCapCircles,
    ⟨removeSource⟩⟩

end SymPlGH.Bridge
