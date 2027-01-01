module

public import SymPlGH.Hardness.Ordinary.HolantQuotient
public import SymPlGH.Statement.Defs

/-!
# Access of a Holant problem on a quotient of the colours

The pullback palette (`Quotient.pullbackPalette`) has the value of the
palette on the image on every well-formed code, and the same codes are
well formed for both. Hence access of the problem on the colours gives
access of the problem on the quotient, by the identity on codes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Quotient

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {n m : ℕ}

/-- The presentation on the colours whose signatures are the pullbacks. -/
def pullbackPresentation (pal : SymPlGH.Statement.Presentation m) (κ : Fin n → Fin m) (w : ℕ) :
    SymPlGH.Statement.Presentation n where
  K := pal.K
  field := pal.field
  algebra := pal.algebra
  dimension := pal.dimension
  coordinates := pal.coordinates
  intoQbar := pal.intoQbar
  palette := pullbackPalette κ (w : pal.K) pal.palette

/-- A row is valid over the pullback palette exactly when it is valid over the original palette. -/
theorem rowValid_pullback {K : Type} [Field K] (κ : Fin n → Fin m) (s : K)
    (side : List (SymPlGH.Statement.Signature K m)) {e : ℕ} (row : Row e) :
    row.Valid (side.map (pullbackSignature κ s)) ↔ row.Valid side := by
  unfold Row.Valid
  simp [List.get_eq_getElem, pullbackSignature]

/-- **Access passes to the quotient.** -/
theorem atomPaletteAccess_of_pullback {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation m) (κ : Fin n → Fin m) (w : ℕ)
    (fib : ∀ j, Fintype.card {i // κ i = j} = w) (hw : (w : pal.K) ≠ 0)
    (access : SymPlGH.Hardness.Sorted.AtomPaletteAccess host (pullbackPresentation pal κ w)) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host pal := by
  obtain ⟨query⟩ := access
  let P' := pullbackPresentation pal κ w
  let lift : PlaneInput pal → PlaneInput P' := fun input =>
    ⟨input.val, ⟨fun row hrow => (rowValid_pullback κ _ pal.palette.left row).mpr (input.property.1.1 row hrow),
      fun row hrow => (rowValid_pullback κ _ pal.palette.right row).mpr (input.property.1.2.1 row hrow),
      input.property.1.2.2.1, input.property.1.2.2.2⟩, input.property.2⟩
  let prog : Program (PlaneInput pal) (PlaneInput P') (planeInputBitEncoding pal) (planeInputBitEncoding P') :=
    { run := lift
      outputSize := PolynomialOutputSize.transport_encoding (rawInputEncoding := planeInputBitEncoding pal)
        (rawOutputEncoding := planeInputBitEncoding pal) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding pal))
      polytime := PolytimeComputable.transport_encoding (rawInputEncoding := planeInputBitEncoding pal)
        (rawOutputEncoding := planeInputBitEncoding pal) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding pal)) }
  let pars : ProgramParsimonious (planeInputBitEncoding pal) (planeInputBitEncoding P')
      (planarHolantTarget pal) (planarHolantTarget P') :=
    { transformProgram := prog
      correct := fun input => holant_pullbackPalette κ w fib hw pal.palette input.val input.property.1 }
  exact ⟨query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding pal) pars).toStructuredFiniteQuery 0)⟩

end SymPlGH.Hardness.Ordinary.Quotient
