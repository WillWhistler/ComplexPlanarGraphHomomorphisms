module

public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape
public import SymPlGH.Problem.Native.NativeFringePacketReplay
public import SymPlGH.Problem.Native.NativeTerminalCounterGroup

/-!
# Placed counter columns at the original signed word addresses

The ambient counter chart is on the same physical ports and currents
as the native packet. Its columns follow the literal Cat and Dual
instructions. The numeric replay continues to store only the addresses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}

local notation "Segment" => NativeSourceOneSegment sources one
local notation "K" => P.field.K

/-- The counter columns at a signed segment retain its physical
cut. Their ambient occupied dimension may exceed that of the
decoder on the same segment. -/
structure CounterBasis (word : Segment) where
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  cut : NativePacketCut R embed word.val.word word.val.currents Index
  columns : cut.FieldBasisColumns
  gauge : cut.SquaredGauge

attribute [instance] CounterBasis.finiteIndex CounterBasis.decidableIndex

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- The counter basis of the empty segment. -/
def CounterBasis.empty : CounterBasis (empty L V one : Segment) :=
  ⟨Unit,NativePacketCut.empty R embed,NativePacketCut.FieldBasisColumns.empty,NativePacketCut.SquaredGauge.unit⟩

/-- The counter basis of a concatenation. -/
def CounterBasis.cat {first last : Segment} (F : CounterBasis first) (G : CounterBasis last) :
    CounterBasis (first.cat L V last) := by
  rcases first with ⟨⟨a,b,n,u,p,X,A⟩,ha,hb⟩
  rcases last with ⟨⟨c,d,m,v,q,Y,B⟩,hc,hd⟩
  change a = one at ha
  change b = one at hb
  change c = one at hc
  change d = one at hd
  subst a b c d
  exact ⟨F.Index × G.Index,F.cut.tensor G.cut,F.columns.tensor G.columns,F.gauge.tensor G.gauge⟩

/-- The counter basis of a dual segment. -/
def CounterBasis.dual {word : Segment} (F : CounterBasis word)
    (conjugate : K →+* K) (compatible : ∀ z, embed (conjugate z) = star (embed z)) :
        CounterBasis (NativeSourceOneSegment.dual word) := by
  rcases word with ⟨⟨a,b,n,u,p,X,A⟩,ha,hb⟩
  change a = one at ha
  change b = one at hb
  subst a b
  exact ⟨F.Index,F.cut.dual,F.columns.dual F.gauge conjugate compatible,F.gauge.dual⟩

variable {Letter : Type}

/-- Interpret a new row with the same addressed native cut as the
source-one packet reader, using the preceding counter columns. -/
def CounterBasis.readNode {T : Type}
    (conjugate : K →+* K) (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (letter : Letter → Segment) (basis : ∀ i, CounterBasis (letter i))
    (previous : T → Segment) (prior : ∀ i, CounterBasis (previous i)) (row : WordNode Letter T) :
    CounterBasis (NativeSourceOneSegment.readNode L V letter previous row) := by
  cases row with
  | empty => exact CounterBasis.empty L V
  | letter i orientation =>
    cases orientation
    · exact basis i
    · exact (basis i).dual conjugate compatible
  | cat u v => exact (prior u).cat L V (prior v)
  | dual i => exact (prior i).dual conjugate compatible

variable {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

end SymPlGH.TwoSorted.NativeSourceOneSegment
