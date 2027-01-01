module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordLeftSiteTransport

/-!
# Stable original right ports through paid pair chords

The original right occurrence and cyclic port order survive every
pair chord, while old edges remain incident to the same numbered
left variable row. This record packages the exact induction data
for an ordered sequence of planar adjacent actions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- An original ordered right port inside a later fixed-language
source, including its current left-variable row number. -/
structure CaiFuOriginalRightPortTransport
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right) where
  lift : RowPort original.val.right → RowPort current.val.right
  rowVal : ∀ position, (lift position).1.val = position.1.val
  portVal : ∀ position, (lift position).2.val = position.2.val
  leftLength : current.val.left.length = original.val.left.length
  rotate : ∀ position,
    lift (rotateRowPorts original.val.right position) =
      rotateRowPorts current.val.right (lift position)
  leftRow : ∀ position,
    (caiFuLeftSiteOfRight current.val current.property.leftOnce
      (lift position)).1.val =
      (caiFuLeftSiteOfRight original.val original.property.leftOnce
        position).1.val

/-- The original source transports its ports identically. -/
def CaiFuOriginalRightPortTransport.refl
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right) :
    CaiFuOriginalRightPortTransport right original original where
  lift := id
  rowVal := by intro; rfl
  portVal := by intro; rfl
  leftLength := rfl
  rotate := by intro; rfl
  leftRow := by intro; rfl

/-- A fixed-label physical pair chord extends an existing original
port transport. The next original port retains its current cyclic
successor and left-row case distinction. -/
noncomputable def CaiFuOriginalRightPortTransport.afterPairChord
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (sites : PairChordSelectedRows current.val)
    (hplane : sites.rawCode.IsPlane)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuOriginalRightPortTransport right original
      (caiFuDoubleOneExistingLabelSource right current sites hplane
        scalar binaryLabel htable) where
  lift position := caiFuPairChordLiftRightPort current.val sites
    binaryLabel.val (transport.lift position)
  rowVal position := by
    rw [caiFuPairChordLiftRightPort_row_val, transport.rowVal]
  portVal position := by
    rw [caiFuPairChordLiftRightPort_port_val, transport.portVal]
  leftLength := by
    change (caiFuDoubleOnePairChordCode current.val sites
      binaryLabel.val).left.length = original.val.left.length
    exact (congrArg List.length
      (caiFuDoubleOnePairChordCode_left current.val sites
        binaryLabel.val)).trans
      (sites.rawCode_left_length.trans transport.leftLength)
  rotate position := by
    change caiFuPairChordLiftRightPort current.val sites binaryLabel.val
        (transport.lift
          (rotateRowPorts original.val.right position)) =
      rotateRowPorts
        (caiFuDoubleOnePairChordCode current.val sites binaryLabel.val).right
        (caiFuPairChordLiftRightPort current.val sites binaryLabel.val
          (transport.lift position))
    rw [transport.rotate,
      caiFuPairChordLiftRightPort_rotate]
  leftRow position := by
    exact (caiFuPairChordLiftRightPort_leftRow_val
      current.val sites binaryLabel.val
      current.property.leftOnce
      (caiFuDoubleOneExistingLabelSource right current sites hplane
        scalar binaryLabel htable).property.leftOnce
      (transport.lift position)).trans (transport.leftRow position)

end SymPlGH.Bridge
