module

public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut
public import SymPlGH.Problem.ArchivedHostStripPackets
public import SymPlGH.Problem.Native.NativeGroupedFringePayments

/-!
# Field lifts of the original occupied word charts

The fixed letter charts lift to the same presentation on every
addressed word. Juxtaposition uses the two ordered restrictions.
A genuine dual reverses the slots and uses the field conjugation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open Matrix SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one
local notation "Colour" => Fin l ⊕ Fin r

/-- Every entry in the selected chart has a lift to the original
number field. The chosen occupied coordinates are the chart's own. -/
def HasFieldChart (A : Packet) : Prop :=
  ∀ (pins : Fin A.val.arity → Colour) (point : A.val.Index),
    ∃ value : P.field.K, embed value = A.val.packet.cut.chart pins point

include L in
/-- The dual of a packet with a field chart has a field chart. -/
theorem HasFieldChart.dual (A : Packet) (field : A.HasFieldChart) : A.dual.HasFieldChart := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,left,right⟩
  change a = one at left
  change b = one at right
  subst a b
  intro pins point
  obtain ⟨value,read⟩ := field (pins ∘ Fin.rev) point
  refine ⟨L.conjugate value,?_⟩
  change embed (L.conjugate value) = star (F.cut.chart (pins ∘ Fin.rev) point)
  rw [L.compatible,read]

set_option maxRecDepth 1950 in
/-- The concatenation of packets with field charts has a field chart. -/
theorem HasFieldChart.cat (A B : Packet) (first : A.HasFieldChart) (second : B.HasFieldChart) :
    (cat L V A B).HasFieldChart := by
  rcases A with ⟨⟨a,b,n,u,p,X,F⟩,left,right⟩
  rcases B with ⟨⟨c,d,m,v,q,Y,G⟩,left',right'⟩
  change a = one at left
  change b = one at right
  change c = one at left'
  change d = one at right'
  subst a b c d
  intro pins point
  let cut := (Fin.appendEquiv n m).symm pins
  obtain ⟨x,readLeft⟩ := first cut.1 point.1
  obtain ⟨y,readRight⟩ := second cut.2 point.2
  refine ⟨x*y,?_⟩
  change embed (x*y) = F.cut.chart cut.1 point.1 * G.cut.chart cut.2 point.2
  rw [map_mul,readLeft,readRight]

/-- An exact field state represents the original basis column. -/
theorem HasFieldChart.state (A : Packet) (field : A.HasFieldChart) (point : A.val.Index) :
    ∃ state : PortState P A.val.arity, ∀ p, embed (state p) = A.val.packet.cut.chart p point := by
  choose read exact using fun pins => field pins point
  exact ⟨read,exact⟩

end SymPlGH.TwoSorted.NativeSourceOneSegment

namespace SymPlGH.Record.NativeArchivedHostStrip

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {dag : WordDag ℕ n} {ports : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

end SymPlGH.Record.NativeArchivedHostStrip

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

end SymPlGH.TwoSorted.NativeFringeEntry
