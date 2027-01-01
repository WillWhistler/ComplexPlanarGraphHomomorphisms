module

public import SymPlGH.Problem.Initial.InitialMixedEntranceLaneWriter

/-!
# Count the original old and physical host addresses

The left header includes every physical host rail, after the signed
old lane column. The right header is the signed column alone.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted NativeSourceOneRoster FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)

abbrev N_initialMixedEntranceBaseCounts := natBitEncoding
abbrev U_initialMixedEntranceBaseCounts := unaryNatBitEncoding
abbrev Keys_initialMixedEntranceBaseCounts := listBitEncoding entranceHalfLaneKeyBits
abbrev Rows_initialMixedEntranceBaseCounts := listBitEncoding N_initialMixedEntranceBaseCounts
abbrev Source_initialMixedEntranceBaseCounts := fieldedNonzeroConnectedInputBits D.residuePalette

def originalHostCountProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) ℕ (Source_initialMixedEntranceBaseCounts (D := D)) U_initialMixedEntranceBaseCounts :=
  let seed := fieldedNonzeroConnectedSeedProgram D.residuePalette
  let map := (seededCheckerboardMapProgram.restrictInput (predicate := HasEvenCheckerboardLaw D.residuePalette)).comp seed
  let tables := (projectFirst checkerboardMapBits N_initialMixedEntranceBaseCounts).comp map
  (framedListLengthUnary N_initialMixedEntranceBaseCounts).comp ((projectFirst Rows_initialMixedEntranceBaseCounts Rows_initialMixedEntranceBaseCounts).comp tables)

/-- Count the exact shared header before adding either paid bank band. -/
def fieldedInitialMixedEntranceBaseCountsProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (ℕ × ℕ) (Source_initialMixedEntranceBaseCounts (D := D)) (prodBitEncoding U_initialMixedEntranceBaseCounts U_initialMixedEntranceBaseCounts) :=
  let types := fieldedInitialMixedEntranceLaneKeysProgram ML MR DL DR M C divides twoPower
  let size := framedListLengthUnary entranceHalfLaneKeyBits
  let old := (size.comp (projectFirst Keys_initialMixedEntranceBaseCounts Keys_initialMixedEntranceBaseCounts)).comp types
  let right := (size.comp (projectSecond Keys_initialMixedEntranceBaseCounts Keys_initialMixedEntranceBaseCounts)).comp types
  (addUnary.comp (old.fanout (originalHostCountProgram (D := D)))).fanout right

end SymPlGH.Record
