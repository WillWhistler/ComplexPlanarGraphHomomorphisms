module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeVariables

/-!
# Reindexing physical face-gauge assignments

The consecutive base variables are exactly the typed face, vertex
charge, and local-prefix coordinates. The equivalence below is only a
change of indexing; it does not impose the charge-gate equations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- A base assignment is one face function, one vertex-charge
function, and one local-prefix function. -/
noncomputable def MapTreeCotreeCertificate.physicalBaseAssignmentEquiv
    (Value : Type) :
    (Fin certificate.physicalBaseVariableCount → Value) ≃
      (NumericFace code → Value) ×
        ((NumericMapVertex code → Value) ×
          ({site : NumericMapVertex code × ℕ //
            site ∈ certificate.primalLocalPrefixSites} → Value)) :=
  (finiteThreeBlockAssignmentEquiv
    certificate.physicalFaceVariableCount
    certificate.physicalChargeVariableCount
    certificate.physicalPrefixVariableCount Value).trans
    (Equiv.prodCongr
      (Equiv.arrowCongr
        (canonicalNumericFaceEquiv code hwell)
        (Equiv.refl Value))
      (Equiv.prodCongr
        (Equiv.arrowCongr
          (canonicalNumericVertexEquiv code hwell)
          (Equiv.refl Value))
        (Equiv.arrowCongr
          certificate.primalPhysicalPrefixSiteTypedEquiv
          (Equiv.refl Value))))

/-- The physical base assignment equivalence sends an assignment to coordinates whose face
    coordinate at a face is the assignment's value at that face's variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalBaseAssignmentEquiv_face
    (Value : Type)
    (assignment : Fin certificate.physicalBaseVariableCount → Value)
    (face : NumericFace code) :
    (certificate.physicalBaseAssignmentEquiv Value assignment).1 face =
      assignment (certificate.physicalFaceVariable face) := by
  rfl

/-- The physical base assignment equivalence sends an assignment to coordinates whose charge
    coordinate at a vertex is the assignment's value at that vertex's charge variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalBaseAssignmentEquiv_charge
    (Value : Type)
    (assignment : Fin certificate.physicalBaseVariableCount → Value)
    (vertex : NumericMapVertex code) :
    (certificate.physicalBaseAssignmentEquiv Value assignment).2.1 vertex =
      assignment (certificate.physicalChargeVariable vertex) := by
  rfl

/-- The physical base assignment equivalence reads a prefix site from the assignment at its prefix
    variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalBaseAssignmentEquiv_prefix
    (Value : Type)
    (assignment : Fin certificate.physicalBaseVariableCount → Value)
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    (certificate.physicalBaseAssignmentEquiv Value assignment).2.2 site =
      assignment (certificate.physicalPrefixVariable site) := by
  rfl

/-- The physical root-face pin is exactly the root condition on the
face function; charge and prefix functions remain free here. -/
noncomputable def MapTreeCotreeCertificate.physicalPinnedBaseAssignmentEquiv
    {G : Type} [Group G] :
    {assignment : Fin certificate.physicalBaseVariableCount → G //
      assignment
        (certificate.physicalFaceVariable certificate.dual.root) = 1} ≃
      certificate.dual.RootFixed (G := G) ×
        ((NumericMapVertex code → G) ×
          ({site : NumericMapVertex code × ℕ //
            site ∈ certificate.primalLocalPrefixSites} → G)) := by
  let e := certificate.physicalBaseAssignmentEquiv G
  let first :
      {assignment : Fin certificate.physicalBaseVariableCount → G //
        assignment
          (certificate.physicalFaceVariable certificate.dual.root) = 1} ≃
      {parts : (NumericFace code → G) ×
          ((NumericMapVertex code → G) ×
            ({site : NumericMapVertex code × ℕ //
              site ∈ certificate.primalLocalPrefixSites} → G)) //
        parts.1 certificate.dual.root = 1} :=
    Equiv.subtypeEquiv e (fun assignment => by
      change assignment
          (certificate.physicalFaceVariable certificate.dual.root) = 1 ↔
        (certificate.physicalBaseAssignmentEquiv G assignment).1
          certificate.dual.root = 1
      rw [certificate.physicalBaseAssignmentEquiv_face])
  let second :
      {parts : (NumericFace code → G) ×
          ((NumericMapVertex code → G) ×
            ({site : NumericMapVertex code × ℕ //
              site ∈ certificate.primalLocalPrefixSites} → G)) //
        parts.1 certificate.dual.root = 1} ≃
      certificate.dual.RootFixed (G := G) ×
        ((NumericMapVertex code → G) ×
          ({site : NumericMapVertex code × ℕ //
            site ∈ certificate.primalLocalPrefixSites} → G)) := {
    toFun := fun parts => (⟨parts.1.1, parts.2⟩, parts.1.2)
    invFun := fun parts => ⟨(parts.1.1, parts.2), parts.1.2⟩
    left_inv := by
      intro parts
      apply Subtype.ext
      rfl
    right_inv := by
      intro parts
      rfl }
  exact first.trans second

/-- For a group-valued assignment that is `1` at the dual root face, the pinned equivalence gives
    face coordinate at a face equal to the assignment's value at that face's variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedBaseAssignmentEquiv_face
    {G : Type} [Group G]
    (assignment :
      {assignment : Fin certificate.physicalBaseVariableCount → G //
        assignment
          (certificate.physicalFaceVariable certificate.dual.root) = 1})
    (face : NumericFace code) :
    (certificate.physicalPinnedBaseAssignmentEquiv assignment).1.1 face =
      assignment.1 (certificate.physicalFaceVariable face) := by
  rfl

/-- For a group-valued assignment that is `1` at the dual root face, the pinned equivalence gives
    charge coordinate at a vertex equal to the assignment's value at that vertex's charge variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedBaseAssignmentEquiv_charge
    {G : Type} [Group G]
    (assignment :
      {assignment : Fin certificate.physicalBaseVariableCount → G //
        assignment
          (certificate.physicalFaceVariable certificate.dual.root) = 1})
    (vertex : NumericMapVertex code) :
    (certificate.physicalPinnedBaseAssignmentEquiv assignment).2.1 vertex =
      assignment.1 (certificate.physicalChargeVariable vertex) := by
  rfl

/-- The pinned physical base assignment equivalence reads a prefix site from the assignment at its
    prefix variable. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedBaseAssignmentEquiv_prefix
    {G : Type} [Group G]
    (assignment :
      {assignment : Fin certificate.physicalBaseVariableCount → G //
        assignment
          (certificate.physicalFaceVariable certificate.dual.root) = 1})
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    (certificate.physicalPinnedBaseAssignmentEquiv assignment).2.2 site =
      assignment.1 (certificate.physicalPrefixVariable site) := by
  rfl

end SymPlGH.Bridge
