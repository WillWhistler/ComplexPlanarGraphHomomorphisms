module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStageConstraint
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOrdinalGadgetEquiv
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftCount

/-!
# Exact left-origin roster for repeated actual gadgets

At each exceptional occurrence the physical substitution inserts one
copy of every left vertex of the fixed actual boundary. This includes
zero-arity copy vertices. Isolated free circles remain separate and
are added only by the generic CSP raw-code padding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

def subtypeSigmaFiberLeft
    {α : Type} {β : α → Type}
    (predicate : (a : α) → β a → Prop) :
    {pair : (Σ a, β a) // predicate pair.1 pair.2} ≃
      Σ a, {b : β a // predicate a b} where
  toFun pair := ⟨pair.1.1, ⟨pair.1.2, pair.2⟩⟩
  invFun pair := ⟨⟨pair.1, pair.2.1⟩, pair.2.2⟩
  left_inv := by intro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by intro ⟨_, ⟨_, _⟩⟩; rfl

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- The left origins of a host with actual ternary gadgets inserted, as an explicit roster. -/
noncomputable def actualOriginLeftEquiv
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])) :
    {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false} ≃
    Fin (foreignVertexCount Q.palette host.code) ×
      {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false} := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let stage (ordinal : Fin (foreignVertexCount Q.palette host.code)) :=
    PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host ordinal
  let e := PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host
  let first :
      {pair : (Σ ordinal : Fin (foreignVertexCount Q.palette host.code),
          PhysicalInsertionStage.GadgetVertex Q []
            [caiFuActualTernarySignature table] family
            (stage ordinal)) //
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family
          (stage pair.1) pair.2).sourceLabel.1 = false} ≃
      {origin : PhysicalInsertedOrigin Q []
          [caiFuActualTernarySignature table] family host //
        origin.sourceLabel.1 = false} :=
    Equiv.subtypeEquiv e (by intro pair; rfl)
  let fiberEquiv (ordinal : Fin (foreignVertexCount Q.palette host.code)) :
      {vertex : PhysicalInsertionStage.GadgetVertex Q []
          [caiFuActualTernarySignature table] family
          (stage ordinal) //
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family
          (stage ordinal) vertex).sourceLabel.1 = false} ≃
      {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false} :=
    (actualStageVertexEquiv Q table actual scalar hscalar htable
      (stage ordinal)).subtypeEquiv (by
        intro vertex
        rw [actualStage_sourceLabel Q table actual scalar
          hscalar htable (stage ordinal) vertex])
  exact first.symm.trans
    ((subtypeSigmaFiberLeft fun ordinal vertex =>
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (stage ordinal) vertex).sourceLabel.1 = false).trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaEquivProd _ _)))

/-- The first coordinate of the left-gadget origin roster is exactly
the physical elimination depth. -/
theorem actualOriginLeftEquiv_depth
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false}) :
    (actualOriginLeftEquiv Q table actual scalar hscalar htable
      host origin).1.val = origin.1.depth := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  change pair.1.val = origin.1.depth
  have hdepth := PhysicalInsertionStage.toOrigin_depth Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1) pair.2
  have hpair := congrArg (fun o => o.depth)
    ((PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1)
  exact hdepth.symm.trans hpair

/-- The left roster's second coordinate retains the literal fixed
gadget vertex ordinal. -/
theorem actualOriginLeftEquiv_localVertexIndex
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false}) :
    ((actualOriginLeftEquiv Q table actual scalar hscalar htable
      host origin).2.1).val = origin.1.localVertexIndex := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  have hpair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1
  change PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2 = origin.1 at hpair
  change (actualStageVertexEquiv Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2).val = origin.1.localVertexIndex
  have hlocal := actualStage_localVertexIndex
    Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1) pair.2
  exact hlocal.symm.trans
    (congrArg (fun x => x.localVertexIndex) hpair)

/-- The left inserted origins of a host code are as many as its foreign vertices times the
    left-labelled vertices of the gadget. -/
theorem actualOriginLeft_card
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])) :
    Fintype.card {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false} =
      foreignVertexCount Q.palette host.code *
        Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} := by
  rw [Fintype.card_congr
    (actualOriginLeftEquiv Q table actual scalar hscalar htable host)]
  simp only [Fintype.card_prod, Fintype.card_fin]

end SymPlGH.Bridge
