module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivAlternativesConcrete
public import SymPlGH.Paper.Section14RecordAssemblyFinal

/-!
# The entry ledger through the private expression at the matrix of the datum (Lemma 14.37)

At the matrix of the datum the ledger clause through a private expression (`Section14Pieces.PrivateTableLedger`) holds
at the pieces of the construction (`privateTableLedger_concrete`): the private expression of every input is that of
the record of its outcome expanded with unread rail caps and the island table of the probes (`privWsI`, `privCI`);
the conversion of the tuples is `privConvP`, with its alternatives at every outcome (`privAlternatives_run`); the
factors are those of the tables of the entries (`plusEntryF`), finite and nonzero; on every covering ledger the entry
of the private expression is that of its data (`PlusEntryLedger.ofData` at `privEntryLedgerDataI`), given the vanishing
off the gate of the carried positions and the root data inside it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
/-- The data of the route kit. -/
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)

/-- The gates of the carried positions of the private expression. -/
local notation "𝐙𝐏" => Program (Input D × List (Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))) Bool
  (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X 𝐑 𝐱))))) BB

/-- The private expansion. -/
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
      (plusIslandTableI X (routeBlocks X) (routeBanks X))

set_option maxHeartbeats 4000000 in
/-- **The entry ledger through the private expression at the matrix of the datum** (Lemma 14.37), given a gate of the
carried positions of the private expression, the vanishing off it and, on every ledger covering the factors of the
tables of the entries, the root data inside it. -/
theorem privateTableLedger_concrete_of (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period)
    (finite : Cq.HasFiniteRawType) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels) (zstarP : 𝐙𝐏)
    (hoff : PrivOffZOpen X (datumLetterOfP X) (datumLetterOfP_run X) NT H zstarP)
    (hroot : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ plusEntryF X 𝐑 𝐱 (plusGateFam X 𝐑 𝐱),
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      PrivRootOpen X Γ k val hval (datumLetterOfP X) (datumLetterOfP_run X) NT H Cq finite zstarP) :
    H.concrete.pieces.PrivateTableLedger :=
  H.concrete.privateTableLedger_of
    ⟨𝐗, privWsI X NT H, privCI X NT H, privConvP X H a₀ dflt,
      fun x _ _ h _ _ hE => privAlternatives_run X NT H a₀ dflt x h hE,
      plusEntryF X 𝐑 𝐱 (plusGateFam X 𝐑 𝐱), plusEntryF_finite X 𝐑 𝐱 (plusGateFam X 𝐑 𝐱),
      zero_not_mem_plusEntryF X 𝐑 𝐱 (plusGateFam X 𝐑 𝐱),
      fun Γ _ _ k val hval => ⟨PlusEntryLedger.ofData (privEntryLedgerDataI X Γ k val hval (datumLetterOfP X)
        (datumLetterOfP_run X) NT H Cq finite zstarP hoff (hroot Γ k val hval))⟩⟩

end SymPlGH.Paper.Section14Record
