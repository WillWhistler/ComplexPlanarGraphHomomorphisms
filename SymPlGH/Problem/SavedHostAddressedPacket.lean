module

public import SymPlGH.Problem.NativePacket.NativePacketAtAddress
public import SymPlGH.Problem.SavedHostAddressedWord
public import SymPlGH.Problem.SavedHostSignedNativeWord

/-!
# The saved host address reads the exact native packet

The old sources and occupied coordinates are preserved. The new
address uses the original product association, which fixes the
carrier type and the forward and reflected passages at that cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

section Addressed

variable (letter : ℕ → ℕ → NativeSourceOneSegment sources one)

namespace SavedHostAddressedWord

local notation "packet" => NativeSourceOneSegment.tapeAt L V letter
variable {n : ℕ} {d : WordDag ℕ n}

/-- Every old address keeps the whole packet, in particular its
chosen occupied support and both field factors. -/
theorem keep_packetAt (w : SavedHostAddressedWord d) (i : Fin n) :
    (packet w.dag).get (w.keep i) = (packet d).get i :=
  NativeSourceOneSegment.tapeAt_get_of_addressedPrefix L V letter d w.dag w.retained w.grows i

/-- The packet through a strip is the strip dual, the old packet and the strip. -/
theorem throughStrip_packetAt (w : SavedHostAddressedWord d) (strip : Fin n) :
    (packet (w.throughStrip strip).dag).get (w.throughStrip strip).root =
      ((packet d).get strip).dual.cat L V (((packet w.dag).get w.root).cat L V ((packet d).get strip)) := by
  simp only [throughStrip,WordDag.afterFringeInterchange,NativeSourceOneSegment.tapeAt_get_last,
    NativeSourceOneSegment.tapeAt_get_castSucc,NativeSourceOneSegment.readNode,keep_packetAt]

/-- The packet of a join is the concatenation of the two packets. -/
theorem join_packetAt (left : SavedHostAddressedWord d) (right : SavedHostAddressedWord left.dag) :
    (packet (left.join right).dag).get (left.join right).root =
      ((packet left.dag).get left.root).cat L V ((packet right.dag).get right.root) := by
  simp only [join,NativeSourceOneSegment.tapeAt_get_last,NativeSourceOneSegment.readNode,keep_packetAt]

end SavedHostAddressedWord

local notation "packet" => NativeSourceOneSegment.tapeAt L V letter
variable {width : ℕ} {old : WordDag ℕ width} {ports : ℕ → PortRow R}
  (strip : ℕ → NativeArchivedHostStrip old ports sources one)
  (fringe : ArchivedHostFringe → NativeSourceOneSegment sources one)

end Addressed

variable (letter : ℕ → NativeSourceOneSegment sources one)

namespace SavedHostAddressedWord

local notation "packet" => NativeSourceOneSegment.tape L V letter
variable {n : ℕ} {d : WordDag ℕ n}

/-- The packet through a strip is the strip dual, the old packet and the strip. -/
@[simp] theorem throughStrip_packet (w : SavedHostAddressedWord d) (strip : Fin n) :
    (packet (w.throughStrip strip).dag).get (w.throughStrip strip).root =
      ((packet d).get strip).dual.cat L V (((packet w.dag).get w.root).cat L V ((packet d).get strip)) := by
  simpa only [NativeSourceOneSegment.tapeAt_const] using
    w.throughStrip_packetAt L V (fun _ => letter) strip

/-- The packet of a join is the concatenation of the two packets. -/
@[simp] theorem join_packet (left : SavedHostAddressedWord d) (right : SavedHostAddressedWord left.dag) :
    (packet (left.join right).dag).get (left.join right).root =
      ((packet left.dag).get left.root).cat L V ((packet right.dag).get right.root) := by
  simpa only [NativeSourceOneSegment.tapeAt_const] using
    left.join_packetAt L V (fun _ => letter) right

end SavedHostAddressedWord

local notation "packet" => NativeSourceOneSegment.tape L V letter
variable {width : ℕ} {old : WordDag ℕ width} {ports : ℕ → PortRow R}
  (strip : ℕ → NativeArchivedHostStrip old ports sources one)
  (fringe : ArchivedHostFringe → NativeSourceOneSegment sources one)

end SymPlGH.Record
