module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalValue
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionConstantScalar

/-!
# Source-paid projective correction for uniform binary insertion

Every appended right binary has the same fixed actual two-port
realization. Therefore its physical elimination correction depends
only on the original occurrence count and the one fixed scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Every binary-core realization carries the scalar supplied with
the one fixed actual boundary. -/
theorem caiFuBinaryCoreFamily_constantScalar
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    (caiFuBinaryCoreSubstitutionFamily Q table actual scalar
      hscalar htable).ConstantScalar Q []
        [caiFuBinaryCoreSignature table] scalar := by
  intro arity label hvalid hforeign
  unfold caiFuBinaryCoreSubstitutionFamily caiFuRightSignatureSubstitutionFamily
  generalize_proofs hunique htableProof hreverse at ⊢
  dsimp only
  cases hunique arity label hvalid hforeign with
  | intro harity hlabel =>
      cases harity
      cases hlabel
      simp [AdjoinedGadgetRealization.ofScaledActualBoundary]

/-- The exact correction for all actual binary insertions is the
inverse scalar raised to the original physical occurrence count. -/
theorem caiFuBinaryCoreElimination_correction_pow
    (Q : Presentation 2)
    (table : (Fin 2 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuBinaryCoreSignature table])) :
    (eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily Q table actual scalar
        hscalar htable) host).correction =
      scalar⁻¹ ^ foreignVertexCount Q.palette host.code :=
  eliminateForeignLabels_correction_pow Q []
    [caiFuBinaryCoreSignature table]
    (caiFuBinaryCoreSubstitutionFamily Q table actual scalar
      hscalar htable) scalar
    (caiFuBinaryCoreFamily_constantScalar Q table actual scalar
      hscalar htable) host

end SymPlGH.Bridge
