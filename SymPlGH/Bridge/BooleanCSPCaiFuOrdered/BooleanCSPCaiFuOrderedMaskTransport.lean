module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordMaskedValue
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPortTransport

/-!
# Transporting left parity targets along the original ordered ports

The physical chord never inserts a left row. Thus a parity target on
the original left-row list has the same numeric row address in every
later source. The two selected chord endpoints are identified with
their original left rows by the original-port transport.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A mask on the original left rows, viewed on the current physical
source by the exact unchanged row numbering. -/
def CaiFuOriginalRightPortTransport.liftMask
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    {original current : CaiFuEQcRawSource right}
    (transport : CaiFuOriginalRightPortTransport right original current)
    (mask : Fin original.val.left.length → Bool) :
    Fin current.val.left.length → Bool :=
  fun row => mask (finCongr transport.leftLength row)

/-- A two-row Boolean target toggle. Pair-chord sites are always on
distinct rows, but the formula itself is useful for any row pair. -/
def caiFuToggleTwoRows {n : ℕ}
    (first second : Fin n) (mask : Fin n → Bool) : Fin n → Bool :=
  fun row => if row = first ∨ row = second then !mask row else mask row

/-- Toggling two rows commutes with reindexing along an equality of sizes. -/
theorem caiFuToggleTwoRows_finCongr
    {m n : ℕ} (h : m = n)
    (first second : Fin m) (first' second' : Fin n)
    (hfirst : finCongr h first = first')
    (hsecond : finCongr h second = second')
    (mask : Fin n → Bool) :
    caiFuToggleTwoRows first second
      (fun row => mask (finCongr h row)) =
    (fun row =>
      caiFuToggleTwoRows first' second' mask (finCongr h row)) := by
  funext row
  have hf : row = first ↔ finCongr h row = first' := by
    rw [← hfirst]
    exact ⟨fun heq => congrArg (finCongr h) heq,
      fun heq => (finCongr h).injective heq⟩
  have hs : row = second ↔ finCongr h row = second' := by
    rw [← hsecond]
    exact ⟨fun heq => congrArg (finCongr h) heq,
      fun heq => (finCongr h).injective heq⟩
  simp only [caiFuToggleTwoRows, hf, hs]

/-- A chord's two current left sites have exactly the original left
row numbers of the two selected original right ports. -/
theorem CaiFuOriginalRightPortTransport.chordSites_originalRows
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hdifferent :
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (transport.lift first)).1 ≠
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (transport.lift second)).1) :
    let sites := caiFuAdjacentPairChordSites current.val
      current.property.leftOnce (transport.lift first)
      (transport.lift second) hdifferent
    finCongr transport.leftLength sites.firstRow =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce first).1 ∧
    finCongr transport.leftLength sites.secondRow =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce second).1 := by
  constructor <;> apply Fin.ext
  · rw [caiFuAdjacentPairChordSites_firstRow]
    exact transport.leftRow first
  · rw [caiFuAdjacentPairChordSites_secondRow]
    exact transport.leftRow second

/-- The parity targets of a current physical chord correspond to
the same two original left-row indices, even after earlier chords. -/
theorem CaiFuOriginalRightPortTransport.toggleMask_commutes
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hdifferent :
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (transport.lift first)).1 ≠
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (transport.lift second)).1)
    (mask : Fin original.val.left.length → Bool) :
    let sites := caiFuAdjacentPairChordSites current.val
      current.property.leftOnce (transport.lift first)
      (transport.lift second) hdifferent
    caiFuPairChordToggleMask current.val sites
        (transport.liftMask mask) =
      transport.liftMask
        (caiFuToggleTwoRows
          (caiFuLeftSiteOfRight original.val
            original.property.leftOnce first).1
          (caiFuLeftSiteOfRight original.val
            original.property.leftOnce second).1 mask) := by
  let sites := caiFuAdjacentPairChordSites current.val
    current.property.leftOnce (transport.lift first)
    (transport.lift second) hdifferent
  obtain ⟨hfirst, hsecond⟩ := transport.chordSites_originalRows
    right original current first second hdifferent
  change caiFuToggleTwoRows sites.firstRow sites.secondRow
      (fun row => mask (finCongr transport.leftLength row)) =
    (fun row => caiFuToggleTwoRows
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce first).1
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce second).1 mask
      (finCongr transport.leftLength row))
  exact caiFuToggleTwoRows_finCongr transport.leftLength
    sites.firstRow sites.secondRow _ _ hfirst hsecond mask

/-- The later source retains the same numeric left-row mask after
one more physical pair chord. -/
theorem CaiFuOriginalRightPortTransport.afterPairChord_liftMask
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (sites : PairChordSelectedRows current.val)
    (hplane : sites.rawCode.IsPlane)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (mask : Fin original.val.left.length → Bool) :
    let hlength :=
      (congrArg List.length
        (caiFuDoubleOnePairChordCode_left current.val sites
          binaryLabel.val)).trans sites.rawCode_left_length
    (transport.afterPairChord right original current sites hplane
      scalar binaryLabel htable).liftMask mask =
    (fun row => transport.liftMask mask
      (finCongr hlength row)) := by
  funext row
  apply congrArg mask
  apply Fin.ext
  rfl

end SymPlGH.Bridge
