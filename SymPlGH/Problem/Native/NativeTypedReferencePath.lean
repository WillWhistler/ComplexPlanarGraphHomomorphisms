module

public import SymPlGH.Problem.Native.NativePaidReferenceEmpty
public import SymPlGH.Core.OpenReferenceTypedNaturality

/-!
# Marked comparison of a reference across original source types

The two passages at a typed junction use the same occupied cut.
When a letter changes source, each frame and its comparison are
read in the physical chart of the new endpoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

section PaidPair

variable {a b c x y : ℕ}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {ui : Fin x → Bool} {uj : Fin y → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {pi : Fin x → R.PortCurrent} {pj : Fin y → R.PortCurrent}
  {U V W X Y : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {A : NativePacketCut R emb u p U} {B : NativePacketCut R emb v q V} {C : NativePacketCut R emb w s W}
  {I : NativePacketCut R emb ui pi X} {J : NativePacketCut R emb uj pj Y}
  {f : Matrix (X × V) (U × X) ℂ} {g : Matrix (Y × W) (V × Y) ℂ}

/-- The two signed carriers use the same intermediate reference
chart and preserve its original occupied support. -/
def NativePacketCut.PaidMap.typedReferenceThroughPair
    (F : (A.tensor I).PaidMap (I.tensor B) f) (G : (B.tensor J).PaidMap (J.tensor C) g) :
    (A.tensor (I.tensor J)).PaidMap ((I.tensor J).tensor C) (referenceCarrierWordPass f g) :=
  let first : (A.tensor (I.tensor J)).PaidMap (I.tensor (B.tensor J)) (referenceTrailingIdentity f Y) :=
    ((F.tensor (identity J)).associateInputRight).associateOutputRight
  let second : (I.tensor (B.tensor J)).PaidMap ((I.tensor J).tensor C)
      (((1 : Matrix X X ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc X Y W) id) :=
    ((identity I).tensor G).associateOutputLeft
  first.series second

end PaidPair

/-- An original occupied cut with its ordered fine ports and
supported coordinate type. The actual projector is in `cut`. -/
structure NativeReferenceChart (R : ResiduePalette P) (emb : P.field.K →+* ℂ) where
  width : ℕ
  shore : Fin width → Bool
  currents : Fin width → R.PortCurrent
  Label : Type
  finite : Fintype Label
  discrete : DecidableEq Label
  cut : @NativePacketCut l r width P R emb shore currents Label finite discrete

namespace NativeReferenceChart

attribute [instance] finite discrete

/-- Concatenate two occupied charts in their original port order. -/
def pair (A B : NativeReferenceChart R emb) : NativeReferenceChart R emb where
  width := A.width + B.width
  shore := Fin.append A.shore B.shore
  currents := Fin.append A.currents B.currents
  Label := A.Label × B.Label
  finite := inferInstance
  discrete := inferInstance
  cut := A.cut.tensor B.cut

/-- The scalar chart has the empty original boundary. -/
def empty (R : ResiduePalette P) (emb : P.field.K →+* ℂ) : NativeReferenceChart R emb where
  width := 0
  shore := Fin.elim0
  currents := 0
  Label := Unit
  finite := inferInstance
  discrete := inferInstance
  cut := NativePacketCut.empty R emb

end NativeReferenceChart

variable {Source : Type*}

/-- The same carrier with both passages and a comparison for
each endpoint type. A comparison may be a fixed linear read. -/
structure TypedMarkedReferenceComparison (A B : Source → NativeReferenceChart R emb)
    (compare : ∀ s, Matrix (B s).Label (A s).Label ℂ) (start stop : Source) where
  carrier : NativeReferenceChart R emb
  first : Matrix (carrier.Label × (A stop).Label) ((A start).Label × carrier.Label) ℂ
  second : Matrix (carrier.Label × (B stop).Label) ((B start).Label × carrier.Label) ℂ
  source : ((A start).cut.tensor carrier.cut).PaidMap (carrier.cut.tensor (A stop).cut) first
  target : ((B start).cut.tensor carrier.cut).PaidMap (carrier.cut.tensor (B stop).cut) second
  natural : TypedReferenceNatural first second (compare start) (compare stop)

namespace TypedMarkedReferenceComparison

variable {A B : Source → NativeReferenceChart R emb}
  {compare : ∀ s, Matrix (B s).Label (A s).Label ℂ}
  {start middle stop : Source}

/-- Consecutive letters with a common source chart have the
physical comparison of their same original carrier word. -/
def pair (L : TypedMarkedReferenceComparison A B compare start middle)
    (H : TypedMarkedReferenceComparison A B compare middle stop) :
        TypedMarkedReferenceComparison A B compare start stop where
  carrier := L.carrier.pair H.carrier
  first := referenceCarrierWordPass L.first H.first
  second := referenceCarrierWordPass L.second H.second
  source := L.source.typedReferenceThroughPair H.source
  target := L.target.typedReferenceThroughPair H.target
  natural := L.natural.pair H.natural

/-- The empty word keeps the original type and only removes
the scalar interval in each of the two positioned charts. -/
def empty (s : Source) : TypedMarkedReferenceComparison A B compare s s where
  carrier := NativeReferenceChart.empty R emb
  first := NativePacketCut.referenceEmptySwap
  second := NativePacketCut.referenceEmptySwap
  source := NativePacketCut.referenceThroughEmpty (A s).cut
  target := NativePacketCut.referenceThroughEmpty (B s).cut
  natural := NativePacketCut.referenceEmptySwap_natural (compare s)

end TypedMarkedReferenceComparison

end SymPlGH.TwoSorted
