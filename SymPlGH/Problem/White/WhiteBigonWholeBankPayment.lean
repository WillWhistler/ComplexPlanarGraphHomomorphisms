module

public import SymPlGH.Problem.White.WhiteBigonWordDirectory
public import SymPlGH.Problem.Original.OriginalHostForwardPassage
public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Pay the whole incoming bank at its saved word handle

The grouped bank uses the exact projector and two native gate
factors of its addressed packet. The compact coefficient comes
from the same fixed ledger as the original literal passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_whiteBigonWholeBankPayment := natBitEncoding
abbrev Input_whiteBigonWholeBankPayment := prodBitEncoding addressedWordBits N_whiteBigonWholeBankPayment
local notation "E" => ScalarLedger G k
local notation "F" => NativePassageFactors E
local notation "Words" => whiteBigonWordBindingBits G k
local notation "Bindings" => listBitEncoding Words

def whiteBigonWholeBankFactorsProgram (left_mirror right_mirror : E →* E) (left right : E)
    (menu : List F) : Program (AddressedWord × ℕ) (WhiteBigonWordFactors G k) Input_whiteBigonWholeBankPayment
      (whiteBigonWordFactorsBits G k) := by
  let table := projectFirst addressedWordBits N_whiteBigonWholeBankPayment
  let root := projectSecond addressedWordBits N_whiteBigonWholeBankPayment
  let row := (singletonFramedList N_whiteBigonWholeBankPayment).comp root
  let operands := (whiteBigonWordBindingsProgram left_mirror right_mirror left right menu).comp (table.fanout row)
  let selected := (selectFramedListGetD Words (0,1,(left,right))).comp
    ((constant Input_whiteBigonWholeBankPayment N_whiteBigonWholeBankPayment 0).fanout operands)
  exact (projectSecond N_whiteBigonWholeBankPayment (whiteBigonWordFactorsBits G k)).comp selected

/-- Read one addressed packet's compact whole-host payment. -/
def whiteBigonWholeBankPaymentProgram (left_mirror right_mirror : E →* E) (left right : E) (menu : List F) :
    Program (AddressedWord × ℕ) E Input_whiteBigonWholeBankPayment (scalarLedgerBits G k) :=
  (whiteBigonNativePaymentProgram left_mirror left right).comp
    (whiteBigonWholeBankFactorsProgram left_mirror right_mirror left right menu)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

variable {q period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {Q : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers Q period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}

end SymPlGH.Record
