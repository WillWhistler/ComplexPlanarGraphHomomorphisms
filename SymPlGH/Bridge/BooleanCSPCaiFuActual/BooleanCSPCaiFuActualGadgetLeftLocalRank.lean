module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftRank
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalLocalRank

/-!
# Physical local order of actual gadget left vertices

The physical insertion retains the fixed gadget's vertex order. The
generic OpenCSP writer chooses a separate fixed finite enumeration of
its internal variables, which also includes free circles. This file
isolates the exact left-vertex rank before that permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- Increasing enumeration of the actual gadget's false-side
vertices in their physical order. -/
noncomputable def PaletteFormalBoundary.physicalLeftOrderSlot
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) :
    {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false} ≃
    Fin (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false}) :=
  (Fintype.orderIsoFinOfCardEq _ rfl).symm.toEquiv

/-- The same-occurrence earlier-origin count is the physical local
index of the corresponding actual gadget left vertex. -/
theorem actualOriginLeft_sameDepth_localRank
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false}) :
    let roster := actualOriginLeftEquiv Q table actual scalar
      hscalar htable host
    Fintype.card {prior :
        {prior : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          prior.sourceLabel.1 = false} //
      prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex} =
      (actual.physicalLeftOrderSlot (roster origin).2).val := by
  dsimp only
  let roster := actualOriginLeftEquiv Q table actual
    scalar hscalar htable host
  letI : LinearOrder
      {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false} := inferInstance
  have hproperties (prior :
      {prior : PhysicalInsertedOrigin Q []
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) host //
        prior.sourceLabel.1 = false}) :
      (prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex) ↔
      ((roster prior).1 = (roster origin).1 ∧
        (roster prior).2 < (roster origin).2) := by
    have hdepthPrior := actualOriginLeftEquiv_depth Q table actual
      scalar hscalar htable host prior
    have hdepthOrigin := actualOriginLeftEquiv_depth Q table actual
      scalar hscalar htable host origin
    have hlocalPrior := actualOriginLeftEquiv_localVertexIndex Q
      table actual scalar hscalar htable host prior
    have hlocalOrigin := actualOriginLeftEquiv_localVertexIndex Q
      table actual scalar hscalar htable host origin
    have hdepth : (roster prior).1 = (roster origin).1 ↔
        prior.1.depth = origin.1.depth := by
      rw [Fin.ext_iff, hdepthPrior, hdepthOrigin]
    have hlocal : (roster prior).2 < (roster origin).2 ↔
        prior.1.localVertexIndex < origin.1.localVertexIndex := by
      change ((roster prior).2.1).val <
        ((roster origin).2.1).val ↔ _
      rw [hlocalPrior, hlocalOrigin]
    exact (and_congr hdepth hlocal).symm
  let repack :
      {prior :
          {prior : PhysicalInsertedOrigin Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable) host //
            prior.sourceLabel.1 = false} //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} ≃
      {prior :
          {prior : PhysicalInsertedOrigin Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable) host //
            prior.sourceLabel.1 = false} //
        (roster prior).1 = (roster origin).1 ∧
          (roster prior).2 < (roster origin).2} :=
    (Equiv.refl _).subtypeEquiv hproperties
  calc
    Fintype.card {prior :
        {prior : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          prior.sourceLabel.1 = false} //
      prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex} =
      Fintype.card {prior :
        {prior : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          prior.sourceLabel.1 = false} //
        (roster prior).1 = (roster origin).1 ∧
          (roster prior).2 < (roster origin).2} :=
      Fintype.card_congr repack
    _ = Fintype.card {left :
          {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} //
          left < (roster origin).2} :=
      card_fixed_fiber_filter_of_equiv roster (roster origin).1
        (fun left => left < (roster origin).2)
    _ = (actual.physicalLeftOrderSlot (roster origin).2).val := by
      exact finiteLinearOrder_earlier_card
        {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} (roster origin).2

/-- Closed physical left-row address: source variables, earlier
occurrence blocks, and the fixed gadget-local left order. -/
theorem actualCanonicalInsertedLeft_physicalRank_orderSlot
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let roster := actualOriginLeftEquiv Q table actual
      scalar hscalar htable
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)
    (canonicalFinalLeftRowEquiv Q
      [caiFuActualTernarySignature table] source family
        (.inr origin)).val =
      source.val.left.length +
      origin.1.depth *
        Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} +
      (actual.physicalLeftOrderSlot (roster origin).2).val := by
  dsimp only
  rw [actualCanonicalInsertedLeft_physicalRank]
  exact congrArg
    (fun count => source.val.left.length +
      origin.1.depth *
        Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} + count)
    (actualOriginLeft_sameDepth_localRank Q table actual scalar
      hscalar htable
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source) origin)

end SymPlGH.Bridge
