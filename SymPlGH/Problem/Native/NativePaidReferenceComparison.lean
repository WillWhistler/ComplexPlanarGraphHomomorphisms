module

public import SymPlGH.Problem.Native.NativePaidReferencePair
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.Native.NativeWordDag

/-!
# Reference comparison along an original marked word

A letter uses the same occupied carrier in both reference charts.
Concatenation keeps its physical cuts and composes the two
passages in order. An available marked comparison gives an exact
cross-multiplied equality of the two original field tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix
open scoped Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Both original passages of one carrier, on the same signed
physical cut. The comparison may be a fixed linear chart map. -/
structure MarkedReferenceComparison (A : NativePacketCut R emb u p U) (B : NativePacketCut R emb v q V)
    (compare : Matrix V U ℂ) where
  width : ℕ
  shore : Fin width → Bool
  currents : Fin width → R.PortCurrent
  Label : Type
  finite : Fintype Label
  discrete : DecidableEq Label
  cut : @NativePacketCut l r width P R emb shore currents Label finite discrete
  first : Matrix (Label × U) (U × Label) ℂ
  second : Matrix (Label × V) (V × Label) ℂ
  source : (A.tensor cut).PaidMap (cut.tensor A) first
  target : (B.tensor cut).PaidMap (cut.tensor B) second
  natural : MatrixPassNatural first second compare

namespace MarkedReferenceComparison

attribute [instance] finite discrete

variable {A : NativePacketCut R emb u p U} {B : NativePacketCut R emb v q V}
  {compare : Matrix V U ℂ}

/-- Concatenate the original signed carriers. The comparison
moves through both passages on their occupied cuts. -/
def pair (first second : MarkedReferenceComparison A B compare) :
    MarkedReferenceComparison A B compare where
  width := first.width + second.width
  shore := Fin.append first.shore second.shore
  currents := Fin.append first.currents second.currents
  Label := first.Label × second.Label
  finite := inferInstance
  discrete := inferInstance
  cut := first.cut.tensor second.cut
  first := successiveCarrierPassage first.first second.first
  second := successiveCarrierPassage first.second second.second
  source := first.source.referenceThroughPair second.source
  target := first.target.referenceThroughPair second.target
  natural := first.natural.successiveCarrier second.natural

variable {Letter : Type*}

/-- Interpret one word instruction in the two orientations. The
dual branch reverses the order of the physical concatenation and
uses the genuine forward map of each reversed letter. -/
def onNode {n : ℕ} (empty : MarkedReferenceComparison A B compare)
    (letter : Letter × Bool → MarkedReferenceComparison A B compare)
    (before : Fin n → Bool → MarkedReferenceComparison A B compare)
    (instruction : WordNode Letter (Fin n)) (reversed : Bool) :
    MarkedReferenceComparison A B compare :=
  match instruction with
  | .empty => empty
  | .letter name old => letter (name,old ^^ reversed)
  | .cat left right =>
    if reversed then (before right true).pair (before left true)
    else (before left false).pair (before right false)
  | .dual old => before old (!reversed)

/-- Interpret the literal addressed word program. Each added row
refers to the original addresses of its supplied operands. -/
def atAddress (empty : MarkedReferenceComparison A B compare)
    (letter : Letter × Bool → MarkedReferenceComparison A B compare) :
    {n : ℕ} → WordDag Letter n → Fin n → Bool → MarkedReferenceComparison A B compare
  | _, .nil, slot, _ => slot.elim0
  | _, .push before instruction, slot, reversed =>
    Fin.lastCases (onNode empty letter (atAddress empty letter before) instruction reversed)
      (fun i => atAddress empty letter before i reversed) slot

/-- At the last address, the pushed word is read by the new instruction. -/
@[simp] theorem atAddress_push_last (empty : MarkedReferenceComparison A B compare)
    (letter : Letter × Bool → MarkedReferenceComparison A B compare)
    {n : ℕ} (before : WordDag Letter n) (instruction : WordNode Letter (Fin n)) (reversed : Bool) :
    atAddress empty letter (before.push instruction) (Fin.last n) reversed =
      onNode empty letter (atAddress empty letter before) instruction reversed := by
  rw [atAddress,Fin.lastCases_last]

/-- At earlier addresses, pushing an instruction does not change the read. -/
@[simp] theorem atAddress_push_castSucc (empty : MarkedReferenceComparison A B compare)
    (letter : Letter × Bool → MarkedReferenceComparison A B compare)
    {n : ℕ} (before : WordDag Letter n) (instruction : WordNode Letter (Fin n))
    (slot : Fin n) (reversed : Bool) :
    atAddress empty letter (before.push instruction) slot.castSucc reversed =
      atAddress empty letter before slot reversed := by
  rw [atAddress,Fin.lastCases_castSucc]

end MarkedReferenceComparison

end SymPlGH.TwoSorted
