module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginPortArity
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStagePorts
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPairingInserted

/-!
# Final paired ports of a selected actual gadget

The actual ternary gadget may be inserted after other exceptional
occurrences. This proof follows its selected stage through the same
recursive physical elimination and retains the exact final mates of
internal gadget edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- An internal edge of the gadget chosen at any physical scanner
stage is still paired between those two exact origin ports in the
final labelled code. -/
theorem actualStage_internalEdge_finalPairing
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) host ordinal)
    (first second : PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) stage)
    (firstPort : Fin ((PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) stage first).sourceArity))
    (secondPort : Fin ((PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable) stage second).sourceArity))
    (hpair : actual.gadget.shape.pairing
        (actual.gadget.shape.portFlag
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            stage first)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable stage first) firstPort)) =
      actual.gadget.shape.portFlag
        (actualStageVertexEquiv Q table actual scalar hscalar htable
          stage second)
        (Fin.cast (actualStage_sourceArity Q table actual scalar
          hscalar htable stage second) secondPort)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let firstOrigin := PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage first
    let secondOrigin := PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage second
    (eliminateForeignLabels Q [] [caiFuActualTernarySignature table]
      family host).final.code.shape.pairing
      (firstOrigin.finalFlag Q [] [caiFuActualTernarySignature table]
        firstPort) =
      secondOrigin.finalFlag Q [] [caiFuActualTernarySignature table]
        secondPort := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      have hGadget := actualReplacement_gadget_eq
        Q table actual scalar hscalar htable
        currentHost
        (firstForeignVertex Q.palette currentHost.code hpositive)
        (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
      have hlocal :
          (currentHost.replacement Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable)
            (firstForeignVertex Q.palette currentHost.code hpositive)
            (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
            ).gadget.shape.pairing
              ((currentHost.replacement Q []
                [caiFuActualTernarySignature table]
                (caiFuActualTernaryPhysicalFamily
                  Q table actual scalar hscalar htable)
                (firstForeignVertex Q.palette currentHost.code hpositive)
                (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
                ).gadget.shape.portFlag first firstPort) =
          (currentHost.replacement Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable)
            (firstForeignVertex Q.palette currentHost.code hpositive)
            (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
            ).gadget.shape.portFlag second secondPort := by
        have hshape :
            (currentHost.replacement Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable)
              (firstForeignVertex Q.palette currentHost.code hpositive)
              (firstForeignVertex_foreign Q.palette currentHost.code
                hpositive)).gadget.shape = actual.gadget.shape :=
          congrArg LabelledCode.shape hGadget
        exact shape_pairing_port_cast hshape
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            (.now hpositive) first)
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            (.now hpositive) second)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable (.now hpositive) first) firstPort)
          (Fin.cast (actualStage_sourceArity Q table actual scalar
            hscalar htable (.now hpositive) second) secondPort)
          first second
          (by simpa [PhysicalInsertionStage.toOrigin,
              PhysicalInsertedOrigin.localVertexIndex] using
            (actualStage_localVertexIndex Q table actual scalar
              hscalar htable (.now hpositive) first))
          (by simpa [PhysicalInsertionStage.toOrigin,
              PhysicalInsertedOrigin.localVertexIndex] using
            (actualStage_localVertexIndex Q table actual scalar
              hscalar htable (.now hpositive) second))
          firstPort secondPort rfl rfl hpair
      simpa only [actualStageGadgetCode,
        PhysicalInsertionStage.toOrigin,
        PhysicalInsertedOrigin.finalFlag,
        PhysicalInsertedOrigin.finalPort,
        PhysicalInsertedOrigin.finalVertex,
        PhysicalInsertedOrigin.sourceArity,
        actualStageVertexEquiv, actualStage_sourceArity] using
        (eliminateForeignLabelsInsertedVertex_pairing
          Q [] [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable)
          _ hpositive first second firstPort secondPort hlocal)
  | later hpositive rest ih =>
      rename_i currentHost ordinal
      let family := caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable
      let next := nextForeignHost Q []
        [caiFuActualTernarySignature table] family
        currentHost hpositive
      have hrest := ih first second firstPort secondPort hpair
      have hcode := eliminateForeignLabels_finalCode_step
        Q [] [caiFuActualTernarySignature table]
        family currentHost hpositive
      have hshape :
          (eliminateForeignLabels Q []
            [caiFuActualTernarySignature table]
            family currentHost).final.code.shape =
          (eliminateForeignLabels Q []
            [caiFuActualTernarySignature table]
            family next).final.code.shape :=
        congrArg LabelledCode.shape hcode
      exact shape_pairing_port_cast hshape
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family rest first).finalVertex
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family rest second).finalVertex
        ((PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family rest first).finalPort Q []
          [caiFuActualTernarySignature table] firstPort)
        ((PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family rest second).finalPort Q []
          [caiFuActualTernarySignature table] secondPort)
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family (.later hpositive rest) first).finalVertex
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family (.later hpositive rest) second).finalVertex
        (by rfl) (by rfl)
        ((PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family (.later hpositive rest) first).finalPort Q []
          [caiFuActualTernarySignature table] firstPort)
        ((PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table]
          family (.later hpositive rest) second).finalPort Q []
          [caiFuActualTernarySignature table] secondPort)
        rfl rfl hrest

end SymPlGH.Bridge
