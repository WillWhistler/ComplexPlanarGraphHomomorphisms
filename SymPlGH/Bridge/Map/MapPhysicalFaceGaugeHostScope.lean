module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeAssignment
public import SymPlGH.Bridge.Map.MapPrimalPhysicalRowRotation
public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeRecordFunction

/-!
# Physical host scope of a bent face-gauge row

The host ports of a physical vertex name its initial face, the local
prefix variables in cyclic order, and its total vertex charge. The
scope is indexed by the three disjoint base-variable blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Core
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- A local prefix slot determines its unique typed physical site. -/
noncomputable def MapTreeCotreeCertificate.primalLocalPrefixSite
    (vertex : NumericMapVertex code)
    (slot : Fin (certificate.primalLocalFrontRow vertex).length) :
    {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites} :=
  ⟨(vertex, slot.val + 1),
    (certificate.primalLocalPrefixSites_mem_iff vertex
      (slot.val + 1)).mpr (by omega)⟩

/-- The physical face-gauge host tuple is an exact scope in the base
variable range. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalHostScope
    (vertex : NumericMapVertex code) :
    Fin ((certificate.primalLocalFrontRow vertex).length + 2) →
      Fin certificate.physicalBaseVariableCount :=
  Fin.cons
    (certificate.physicalFaceVariable
      (numericFaceBefore code hwell
        (certificate.primalPhysicalVertexStart vertex)))
    (Fin.snoc
      (fun slot =>
        certificate.physicalPrefixVariable
          (certificate.primalLocalPrefixSite vertex slot))
      (certificate.physicalChargeVariable vertex))

/-- The host scope at slot zero is the face variable before the vertex. -/
@[simp] theorem MapTreeCotreeCertificate.primalPhysicalHostScope_initial
    (vertex : NumericMapVertex code) :
    certificate.primalPhysicalHostScope vertex 0 =
      certificate.physicalFaceVariable
        (numericFaceBefore code hwell
          (certificate.primalPhysicalVertexStart vertex)) := by
  rfl

/-- The host scope at a later slot is a prefix variable. -/
@[simp] theorem MapTreeCotreeCertificate.primalPhysicalHostScope_prefix
    (vertex : NumericMapVertex code)
    (slot : Fin (certificate.primalLocalFrontRow vertex).length) :
    certificate.primalPhysicalHostScope vertex
        ⟨slot.val + 1, by omega⟩ =
      certificate.physicalPrefixVariable
        (certificate.primalLocalPrefixSite vertex slot) := by
  change certificate.primalPhysicalHostScope vertex
      (Fin.castSucc slot).succ = _
  simp [MapTreeCotreeCertificate.primalPhysicalHostScope]

/-- The physical host scope of a vertex has the vertex's charge variable at the position just after
    its local front row and one more entry. -/
@[simp] theorem MapTreeCotreeCertificate.primalPhysicalHostScope_charge
    (vertex : NumericMapVertex code) :
    certificate.primalPhysicalHostScope vertex
        ⟨(certificate.primalLocalFrontRow vertex).length + 1,
          by omega⟩ =
      certificate.physicalChargeVariable vertex := by
  change certificate.primalPhysicalHostScope vertex
      (Fin.last (certificate.primalLocalFrontRow vertex).length).succ = _
  simp [MapTreeCotreeCertificate.primalPhysicalHostScope]

end SymPlGH.Bridge
