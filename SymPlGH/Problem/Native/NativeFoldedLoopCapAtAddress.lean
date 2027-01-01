module

public import SymPlGH.Problem.Native.NativeSignedAdjacentCap
public import SymPlGH.Problem.NativePacket.NativePacketOrderedReindex
public import SymPlGH.Problem.Native.NativeArchivedStripOpening

/-!
# Place a signed cap on the numbered folded loop

The two retained blocks are the actual stem and host packets of
the printed Cat node. The ordered comparison uses their original
product coordinates and field gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one
private abbrev cutOf (A : Packet) := A.val.packet.cut

local notation "Cut" => cutOf

variable {n : ℕ} (letter : ℕ → NativeSourceOneSegment sources one) (words : WordDag ℕ n) (loop stem host : Fin n)
  (printed : words.node loop = .cat stem host)

local notation "At" => Vector.get (tape L V letter words)
local notation "Stem" => (Cut) ((At) stem)
local notation "Host" => (Cut) ((At) host)
local notation "Loop" => (Cut) ((At) loop)

variable {a b c : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y} {C : NativePacketCut R embed w s Z}
  {g : Matrix Unit (Y × Z) ℂ}

end SymPlGH.TwoSorted.NativeSourceOneSegment
