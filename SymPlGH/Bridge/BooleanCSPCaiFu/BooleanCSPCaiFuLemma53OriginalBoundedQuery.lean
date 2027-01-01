module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53AllOccurrenceSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedActualDoubleOneTransfer
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalInterpolation

/-!
# Remove both Lemma 5.3 marks after all mate occurrences

At a fixed parity-arity bound, the source contains two literal right
binary marks and then the two four-port mates. Two identity-byte
right-extension casts align bounded parity palettes with marked
presentations. The paid interpolation removes δ11 and unit EQ₂ in
that order. The prerequisites remain actual nonaffine diagonals and
parity/wire resources in the two bounded palettes; no unbounded
fixed-palette claim is inferred.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

noncomputable section


/-- Exact source resources for the checked right-diagonal
interpolation in one fixed presentation. -/
structure CaiFuLemma53InterpolationResources (Q : Presentation 2) where
  parity : PaletteFormalBoundary Q.palette (fun _ : Fin 3 => true)
  wire : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => true)
  cap : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => false)
  scale : Q.K
  ratio : Q.K
  scaleNonzero : scale ≠ 0
  ratioNonzero : ratio ≠ 0
  ratioFourth : ratio ^ 4 ≠ 1
  parityValue : parity.sourceValue =
    (caiFuEvenParitySignature (F := Q.K) 3).table
  wireValue : ∀ u v : Fin 2,
    wire.sourceValue ![u,v] = if u = v then 1 else 0
  capValue : ∀ u v : Fin 2,
    cap.sourceValue ![u,v] =
      (if u = v then (if u = 0 then scale else scale * ratio) else 0)

abbrev BooleanCSPCaiFuLemma53OriginalBoundedQuery.base (P : Presentation 2) (maxArity : ℕ) :=
  caiFuBoundedEQcPresentation P maxArity
open BooleanCSPCaiFuLemma53OriginalBoundedQuery

private theorem boundarySourceValue_castPalette
    {K : Type} [Field K] {p q : Palette K 2}
    {n : ℕ} {word : Fin n → Bool}
    (h : p = q) (diagram : PaletteFormalBoundary p word) :
    (h ▸ diagram).sourceValue = diagram.sourceValue := by
  cases h
  rfl

/-- A fixed actual boundary survives one right-label append in the
bounded EQc presentation. The physical diagram and every old numeric
label stay unchanged. -/
def caiFuLemma53BoundedRightActualLift
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2)
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary (base P maxArity).palette word) :
    PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (P.extend [] [sig]) maxArity).palette word := by
  let enlarged := diagram.extend [] [sig]
  have hpal := caiFuBoundedRightExtension_palette P maxArity sig
  exact hpal.symm ▸ enlarged

/-- The bounded right lift of a boundary has the value of the boundary. -/
@[simp] theorem caiFuLemma53BoundedRightActualLift_value
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2)
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary (base P maxArity).palette word) :
    (caiFuLemma53BoundedRightActualLift P maxArity sig diagram).sourceValue =
      diagram.sourceValue := by
  unfold caiFuLemma53BoundedRightActualLift
  exact (boundarySourceValue_castPalette
    (caiFuBoundedRightExtension_palette P maxArity sig).symm
    (diagram.extend [] [sig])).trans
      (PaletteFormalBoundary.extend_sourceValue diagram [] [sig])

end

end SymPlGH.Bridge
