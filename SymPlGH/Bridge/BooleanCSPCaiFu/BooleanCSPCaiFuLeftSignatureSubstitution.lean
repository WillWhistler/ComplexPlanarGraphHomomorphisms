module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.SingleLeftDynamicBoundaryQuery

/-!
# Costed substitution of one actual left signature

The closed decoder reads the reversed boundary, and the fixed-palette
compiler pays for the scalar once per actual substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

theorem leftSignature_foreign_unique {K : Type}
    (palette : Palette K 2) (sig : Statement.Signature K 2)
    (arity : ℕ) (label : Bool × ℕ)
    (valid : PaletteLabelValid (palette.extend [sig] []) arity label)
    (foreign : IsForeignLabel palette label) :
    arity = sig.arity ∧ label = (false, palette.left.length) := by
  let reversed : Palette K 2 := ⟨palette.right, palette.left⟩
  have swappedValid :
      PaletteLabelValid (reversed.extend [] [sig]) arity (!label.1, label.2) := by
    rcases label with ⟨side, number⟩
    cases side <;> exact valid
  have swappedForeign : IsForeignLabel reversed (!label.1, label.2) := by
    rcases label with ⟨side, number⟩
    cases side <;> exact foreign
  obtain ⟨width, swappedLabel⟩ :=
    caiFuRightSignature_foreign_unique reversed sig arity _ swappedValid swappedForeign
  refine ⟨width, ?_⟩
  rcases label with ⟨side, number⟩
  cases side
  · simpa [reversed] using swappedLabel
  · simp at swappedLabel

/-- Replace the one appended left signature by its fixed actual
boundary, using standard polynomial query and recovery programs. -/
noncomputable def caiFuLeftSignatureStructuredFiniteQuery
    (P : Presentation 2)
    (sig : Statement.Signature P.K 2)
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin sig.arity => true))
    (scalar : P.K) (scalarNonzero : scalar ≠ 0)
    (value : ∀ ports, actual.sourceValue ports = scalar * sig.table ports) :
    StructuredFiniteQuery
      (planeInputBitEncoding (P.extend [sig] [])) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (P.extend [sig] [])) (planarHolantTarget P) := by
  let family : FixedPaletteSubstitution P [sig] [] :=
    { realization := by
        intro arity label valid foreign
        obtain ⟨width, leftLabel⟩ := leftSignature_foreign_unique P.palette sig arity label valid foreign
        subst arity
        subst label
        exact AdjoinedGadgetRealization.ofScaledActualBoundary P [sig] []
          sig.arity (false, P.palette.left.length) actual scalar scalarNonzero (by
            intro ports
            rw [singletonAppendedLeft_closedDecoder P sig]
            exact value ports) }
  exact {
    toFiniteQuery := gadgetFiniteQuery P [sig] [] family
    queryProgram := gadgetFiniteQueryQueriesProgram P [sig] [] family
    recoveryProgram := gadgetFiniteQueryRecoveryProgram P [sig] [] family
    queryProgram_run := gadgetFiniteQueryQueriesProgram_run P [sig] [] family
    recoveryProgram_run := gadgetFiniteQueryRecoveryProgram_run P [sig] [] family }

end SymPlGH.Bridge
