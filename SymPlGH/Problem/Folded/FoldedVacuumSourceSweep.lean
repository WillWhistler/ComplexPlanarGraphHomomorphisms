module

public import SymPlGH.Problem.Folded.FoldedInteriorVacuumRoster
public import SymPlGH.Problem.Native.NativeCollarBankSweep
public import SymPlGH.Problem.Native.NativeIdentityBankLabel

/-!
# Carry a named source through the measured folded-body route

The original owner and vacuum source names are retained during transport.
The signed bank sweep reads the specified word handles on the
common tape. Only the occupied bank numeral changes at the selected gate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneSegment

/-- The common direction, old word tape, and crossed handles. -/
abbrev FoldedVacuumSweep := Bool × AddressedWord × List ℕ

/-- The common old word tape and each crossed handle's direction. -/
abbrev DirectedVacuumSweep := AddressedWord × List (ℕ × Bool)

abbrev N_foldedVacuumSourceSweep := natBitEncoding
abbrev O_foldedVacuumSourceSweep := optionBitEncoding N_foldedVacuumSourceSweep
abbrev B_foldedVacuumSourceSweep := boolBitEncoding
abbrev FoldedVacuumSourceSweep.Handles := prodBitEncoding addressedWordBits (listBitEncoding N_foldedVacuumSourceSweep)
open FoldedVacuumSourceSweep
abbrev Report := prodBitEncoding B_foldedVacuumSourceSweep Handles
abbrev FoldedVacuumSourceSweep.Slot := CurrentBanks.printedSlotBits
abbrev Source_foldedVacuumSourceSweep := foldedVacuumSourceBits
abbrev Output_foldedVacuumSourceSweep := optionBitEncoding Source_foldedVacuumSourceSweep
abbrev Input_foldedVacuumSourceSweep := prodBitEncoding Report Source_foldedVacuumSourceSweep

/-- The bit encoding of `DirectedVacuumSweep`. -/
abbrev directedVacuumSweepBits : BitEncoding DirectedVacuumSweep :=
  prodBitEncoding addressedWordBits (listBitEncoding (prodBitEncoding N_foldedVacuumSourceSweep B_foldedVacuumSourceSweep))

def optionalBankNumberProgram (c : ℕ) :
    Program (Option ℕ) (Option (Fin c)) O_foldedVacuumSourceSweep (optionBitEncoding (finBitEncoding c)) :=
  fixedFiniteValueTableProgram O_foldedVacuumSourceSweep (optionBitEncoding (finBitEncoding c))
    (List.ofFn (fun i : Fin c => some i.val))
    (fun a => a.bind (fun j => if h : j < c then some ⟨j,h⟩ else none)) none

variable {l r c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {side : Bool} {C : NativeUniformCodeModel R side (if side then rc else lc) embed}
  (D : NativeBankShoreData C) (number : D.Label ≃ Fin c)
  (leafRows : List (WordBlockRoute c)) (default : WordBlockRoute c)

abbrev F_foldedVacuumSourceSweep := finBitEncoding c
abbrev Opt := optionBitEncoding (F_foldedVacuumSourceSweep (c := c))
abbrev FoldedVacuumSourceSweep.History := prodBitEncoding (Opt (c := c)) (listBitEncoding (Opt (c := c)))

def sweptNumberProgram {W : Type} (code : BitEncoding W)
    (sweep : Program (W × Fin c) (Option (Fin c) × List (Option (Fin c)))
      (prodBitEncoding code (F_foldedVacuumSourceSweep (c := c))) (History (c := c))) :
    Program (Option (Fin c) × W) (Option ℕ) (prodBitEncoding (Opt (c := c)) code) O_foldedVacuumSourceSweep := by
  let bank := F_foldedVacuumSourceSweep (c := c)
  let opt := Opt (c := c)
  let prep := (projectSecond bank code).fanout (projectFirst bank code)
  let selected := (projectFirst opt (listBitEncoding opt)).comp (sweep.comp prep)
  let issued := mapOptionWithRetained selected (number D.identityBankLabel)
  exact (ofFiniteDomain (optionBitEncoding (prodBitEncoding bank opt)) O_foldedVacuumSourceSweep
    (fun v : Option (Fin c × Option (Fin c)) => (v.bind Prod.snd).map Fin.val)).comp issued

def vacuumSourceSweepProgram {W : Type} (code : BitEncoding W)
    (sweep : Program (W × Fin c) (Option (Fin c) × List (Option (Fin c)))
      (prodBitEncoding code (F_foldedVacuumSourceSweep (c := c))) (History (c := c))) :
    Program (W × FoldedVacuumSource) (Option FoldedVacuumSource) (prodBitEncoding code Source_foldedVacuumSourceSweep) Output_foldedVacuumSourceSweep := by
  let route := projectFirst code Source_foldedVacuumSourceSweep
  let source := projectSecond code Source_foldedVacuumSourceSweep
  let row := (projectSecond N_foldedVacuumSourceSweep (prodBitEncoding N_foldedVacuumSourceSweep Slot)).comp source
  let read := (projectSecond N_foldedVacuumSourceSweep Slot).comp row
  let sideRead := (projectFirst B_foldedVacuumSourceSweep O_foldedVacuumSourceSweep).comp read
  let start := (optionalBankNumberProgram c).comp ((projectSecond B_foldedVacuumSourceSweep O_foldedVacuumSourceSweep).comp read)
  let selected := (sweptNumberProgram D number code sweep).comp (start.fanout route)
  let keep := ((projectFirst N_foldedVacuumSourceSweep (prodBitEncoding N_foldedVacuumSourceSweep Slot)).comp source).fanout
    (((projectFirst N_foldedVacuumSourceSweep Slot).comp row).fanout (sideRead.fanout selected))
  let present := (optionSome Source_foldedVacuumSourceSweep).comp keep
  let absent := constant (prodBitEncoding code Source_foldedVacuumSourceSweep) Output_foldedVacuumSourceSweep none
  let success := (selectByBool Output_foldedVacuumSourceSweep).comp ((optionIsSome N_foldedVacuumSourceSweep).comp selected |>.fanout (present.fanout absent))
  let same := (ofFiniteDomain B_foldedVacuumSourceSweep B_foldedVacuumSourceSweep (fun b : Bool => b == side)).comp sideRead
  exact (selectByBool Output_foldedVacuumSourceSweep).comp (same.fanout (success.fanout absent))

/-- Transport one original source in a common direction past every
handle. An invalid bank number or other shore prevents issuance. -/
def foldedVacuumSourceSweepProgram : Program (FoldedVacuumSweep × FoldedVacuumSource)
    (Option FoldedVacuumSource) Input_foldedVacuumSourceSweep Output_foldedVacuumSourceSweep :=
  vacuumSourceSweepProgram D number Report (signedBankSweepProgram D number leafRows default)

/-- Transport a source along its directed route and retain its
original owner and source addresses. -/
def directedVacuumSourceSweepProgram : Program (DirectedVacuumSweep × FoldedVacuumSource)
    (Option FoldedVacuumSource) (prodBitEncoding directedVacuumSweepBits Source_foldedVacuumSourceSweep) Output_foldedVacuumSourceSweep :=
  vacuumSourceSweepProgram D number directedVacuumSweepBits (directedBankSweepProgram D number leafRows default)

variable {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (left : CheckerboardEncoderControl R false lc embed) (right : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment source one) (occupied : ∀ a, Nonempty (letter a).val.Index)

end SymPlGH.Record
