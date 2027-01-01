module

public import SymPlGH.Problem.Marked.MarkedChargedCable
public import SymPlGH.Problem.Native.NativeChargedBasedTransport
public import SymPlGH.Problem.Native.NativeCurrentTransportInterface

/-!
# Transport a based current through an old word with port currents

The old word may carry port currents, as the carries of the replay
table do. Its placed passage carries the currents on the word at input
and output; the whole cable, the projected transport and its genuine
mate carry the same currents, and the mirrors used by the twirl carry
their negatives. The transported current, the unitary transport, its
vacuum, decoder and both passage squares are those of Section 14.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {H D U V : Type} [Fintype H] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq H] [DecidableEq D]

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

end SymPlGH.TwoSorted.NativeUniformCodeModel

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side oppositeSide : Bool} {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {word : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "η" => (1 : I → ℂ)
local notation "host" => neutralChannelWord side
local notation "oppositeSite" => (fun _ : Fin 1 => oppositeSide)
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins
local notation "physicalSite[" s "]" => (fun _ : Fin 1 => s)
local notation "siteChart[" c "]" => physicalPinChart (singleHostNumbering c)
local notation "oppositeChart" => physicalPinChart (singleHostNumbering oppositeColour)
local notation "Id" => (1 : Matrix D D ℂ)
local notation "IdI" => (1 : Matrix I I ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "cable[" A "]" => mixedProbePassage A (oppositeProbePassage A)

variable (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom

/-- The literal identity and one physical passage of an old word
whose ports carry the currents `current`, on its occupied chart. Its COPY equation is stated on
the physical colour indices. -/
structure NativeChargedOldWordPassage (R : ResiduePalette P) (side : Bool) (colour : I ↪ Colour)
    (embed : P.field.K →+* ℂ) (word : Fin b → Bool) (current : Fin b → R.PortCurrent)
    (D : Type) [Fintype D] [DecidableEq D] where
  chart : Matrix (Fin b → Colour) D ℂ
  chartIso : chartᴴ * chart = 1
  wire : MarkedRectangularOperator R word word current current
  wireScale : P.field.Kˣ
  wireRead : wire.table.map embed = embed (wireScale : P.field.K) • (chart * chartᴴ)
  passage : Matrix (I × D) (D × I) ℂ
  iso : passageᴴ * passage = 1
  coiso : passage * passageᴴ = 1
  copyNatural : let S := secondProbeExchange passage
    MatrixPassNatural (successiveCablePassage S S) S (δ)ᴴ
  placed : MarkedRectangularOperator R (Fin.append word physicalSite[side]) (Fin.append physicalSite[side] word)
    (Fin.append current 0) (Fin.append 0 current)
  passageScale : P.field.Kˣ
  passageRead : placed.table.map embed = embed (passageScale : P.field.K) •
    (orderedProductChart siteChart[colour] chart * passage *
      (orderedProductChart chart siteChart[colour])ᴴ)

local notation "SourceCrossing" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "own[" J "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
local notation "oppositeCurrent[" J "," S "]" => restrictProbePassage J
  (mixedProbePassage (checkerboardSourceCrossing (PlacedCheckerboardSource.matrix (S false)))
    (checkerboardSourceCrossing (PlacedCheckerboardSource.matrix (S true))))

/-- The exact outcome on the same charged old word and the original
current charts, with the literal transport and its adjoint. -/
structure NativeChargedWholeCurrentTransport
    (control : CheckerboardEncoderControl R side colour embed)
    (root : Atom) (classes : Setoid I) (input : NativeBasedCurrentPlacement C root classes)
    (current : Fin b → R.PortCurrent) (old : NativeChargedOldWordPassage R side colour embed word current D) (opposite : Matrix (D × I) (I × D) ℂ)
    (incoming outgoing : Bool → SourceCrossing) where
  output : NativeBasedCurrentPlacement C root classes
  atomPermutation : Equiv.Perm Atom
  atoms : ∀ a, output.representative * A₀ a * output.representativeᴴ = A₀ (atomPermutation a)
  transport : Matrix (Atom × D) (D × Atom) ℂ
  iso : transportᴴ * transport = 1
  coiso : transport * transportᴴ = 1
  slide : cable[old.passage] * (Id ⊗ₖ C.carriedAtomProbeChart input.representative root) =
    (C.carriedAtomProbeChart output.representative root ⊗ₖ Id) * transport
  inverse : cable[old.passage]ᴴ * (C.carriedAtomProbeChart output.representative root ⊗ₖ Id) =
    (Id ⊗ₖ C.carriedAtomProbeChart input.representative root) * transportᴴ
  wholeCable : MarkedRectangularOperator R (Fin.append word host) (Fin.append host word)
    (Fin.append current 0) (Fin.append 0 current)
  wholeScale : P.field.Kˣ
  wholeRead : wholeCable.table.map embed = embed (wholeScale : P.field.K) •
    (orderedProductChart K old.chart * cable[old.passage] * (orderedProductChart old.chart K)ᴴ)
  placed : MarkedRectangularOperator R (Fin.append word host) (Fin.append host word)
    (Fin.append current 0) (Fin.append 0 current)
  scale : P.field.Kˣ
  read : placed.table.map embed = embed (scale : P.field.K) •
    (orderedProductChart (C.physicalCarriedAtomChart output.representative root) old.chart * transport *
      (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root))ᴴ)
  adjointRead : (placed.adjoint control.mirror).table.map embed =
    embed (control.conjugate (scale : P.field.K)) •
      (orderedProductChart old.chart (C.physicalCarriedAtomChart input.representative root) * transportᴴ *
        (orderedProductChart (C.physicalCarriedAtomChart output.representative root) old.chart)ᴴ)
  vacuum : transport * cornerRegisterEmbedding (sourceVacuum (X := D) root) =
    cornerRegisterEmbedding (targetVacuum (X := D) root)
  decoder : old.passage * (Id ⊗ₖ ((δ)ᴴ * C.carriedAtomProbeChart input.representative root)) =
    (((δ)ᴴ * C.carriedAtomProbeChart output.representative root) ⊗ₖ Id) * transport
  ownSquare : successiveCarrierPassage transport old.passage *
      (Id ⊗ₖ own[C.carriedAtomProbeChart input.representative root]) =
    (own[C.carriedAtomProbeChart output.representative root] ⊗ₖ Id) *
      successiveCarrierPassage old.passage transport
  oppositeSquare : successiveCarrierPassage
      oppositeCurrent[C.carriedAtomProbeChart output.representative root,outgoing] opposite * (IdI ⊗ₖ transport) =
    (transport ⊗ₖ IdI) * successiveCarrierPassage opposite
      oppositeCurrent[C.carriedAtomProbeChart input.representative root,incoming]

namespace NativeUniformCodeModel

variable [Nonempty I]

variable [Nonempty D]

end NativeUniformCodeModel
end SymPlGH.TwoSorted
