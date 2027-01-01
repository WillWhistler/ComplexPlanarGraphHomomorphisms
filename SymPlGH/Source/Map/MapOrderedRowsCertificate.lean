module

public import SymPlGH.Source.Map.MapOrderedShapePresentation

/-!
# Verified numeric rows as an ordered map presentation

A public algorithm may print nested dart rows. To use them for planar
disc substitution, the rows must partition the exact dart carrier
and follow inverse rotation. This finite certificate packages those
three checkable properties and yields the mathematical
`MapOrderedShapePresentation` without choosing a new quotient.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- A complete ordered row table for a numbered map. Each dart occurs
once and local successor is inverse to the map's rotation. -/
structure MapOrderedRowsCertificate (code : MapCode) where
  rows : List (List (Fin code.dartCount))
  injective : Function.Injective
    (fun slot : Σ vertex : Fin rows.length,
      Fin (rows.get vertex).length =>
        (rows.get slot.1).get slot.2)
  surjective : Function.Surjective
    (fun slot : Σ vertex : Fin rows.length,
      Fin (rows.get vertex).length =>
        (rows.get slot.1).get slot.2)
  rotation_prev :
    ∀ (vertex : Fin rows.length)
      (port : Fin (rows.get vertex).length),
      code.rotation ((rows.get vertex).get port) =
        (rows.get vertex).get
          ((finRotate (rows.get vertex).length).symm port)

namespace MapOrderedRowsCertificate

variable {code : MapCode}
    (certificate : MapOrderedRowsCertificate code)

/-- The row certificate gives the exact ordered shape presentation
consumed by clause-disc substitution. -/
noncomputable def toPresentation : MapOrderedShapePresentation code where
  vertexCount := certificate.rows.length
  arity := fun vertex => (certificate.rows.get vertex).length
  flagEquiv := Equiv.ofBijective
    (fun slot : Σ vertex : Fin certificate.rows.length,
      Fin (certificate.rows.get vertex).length =>
        (certificate.rows.get slot.1).get slot.2)
    ⟨certificate.injective, certificate.surjective⟩
  rotation_port := certificate.rotation_prev

/-- The presentation has one vertex per row. -/
@[simp] theorem toPresentation_vertexCount :
    certificate.toPresentation.vertexCount =
      certificate.rows.length :=
  rfl

/-- The arity of a vertex is its row length. -/
@[simp] theorem toPresentation_arity
    (vertex : Fin certificate.rows.length) :
    certificate.toPresentation.arity vertex =
      (certificate.rows.get vertex).length :=
  rfl

/-- The ordered presentation enumerates exactly the supplied row
entries, with their numeric dart values unchanged. -/
@[simp] theorem toPresentation_flagEquiv
    (vertex : Fin certificate.rows.length)
    (port : Fin (certificate.rows.get vertex).length) :
    certificate.toPresentation.flagEquiv ⟨vertex, port⟩ =
      (certificate.rows.get vertex).get port :=
  rfl

end MapOrderedRowsCertificate

end SymPlGH.Source
