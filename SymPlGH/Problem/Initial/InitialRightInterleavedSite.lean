module

public import SymPlGH.Problem.Initial.InitialRightSitePaidRoot
public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBody
public import SymPlGH.Problem.Initial.InitialDegreeTwoDecoderLabel

/-!
# Place the whole original right site in its signed interval order

The original decoded root writes its old output into the selected
source-one cut. Its other output is the same host colour consumed
by the interleaved old arms and black-angle rails.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

/-- Every original site of the nonzero connected input has an
actual incidence, so its signed right arm word is nonempty. -/
theorem initialRightSiteArmCount_pos : 0 < initialRightSiteArmCount D x v := by
  let g := x.val.val.val.val.graph
  let source := g.toOrdinaryInput
  let valid := Classical.choose source.property
  obtain ⟨d,mark⟩ := fieldedNonzeroConnectedInput_incident D.residuePalette x (.inr v)
  let host := publicBoundaryDiscHost source d
  let p := SymPlGH.Medial.computedRotationMap_vertexOrbit_card_eq_degree
    source.val.toPlanarHomMixedCode (source.val.toPlanarHomMixedCode_valid valid) d
  have count : 0 < (source.val.toGraph valid).degree host := by
    rw [source.val.degree_eq_computedMixedSelectedDegree valid]
    change 0 < (source.val.toPlanarHomMixedCode.toMultiGraph
        (source.val.toPlanarHomMixedCode_valid valid)).selectedDegree Finset.univ
        (SymPlGH.Medial.computedRotationDartHost source.val.toPlanarHomMixedCode
        (source.val.toPlanarHomMixedCode_valid valid) d)
    rw [← p]
    let code := source.val.toPlanarHomMixedCode
    let validCode := source.val.toPlanarHomMixedCode_valid valid
    let turn := (SymPlGH.Medial.computedRotationMap code validCode).rotationPermutation
      (SymPlGH.Medial.computedRotationMap_wellFormed code validCode)
    let dec : DecidablePred (turn.SameCycle d) := turn.instDecidableRelSameCycle d
    have same := @Finset.filter_congr_decidable _ Finset.univ (turn.SameCycle d) dec
      (Classical.decPred (turn.SameCycle d))
    change 0 < (@Finset.filter _ (turn.SameCycle d) (Classical.decPred _) Finset.univ).card
    rw [← same]
    exact Finset.card_pos.mpr ⟨d,(@Finset.mem_filter _ (turn.SameCycle d) dec _ _).mpr
      ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.refl _ _⟩⟩
  have named : finSumFinEquiv (.inr v : PublicExteriorSite g) = host := by
    rw [← mark]
    exact finSumFinEquiv.apply_symm_apply host
  have degree := ordinaryDegree_eq_twoSorted g (.inr v)
  change (source.val.toGraph valid).degree (finSumFinEquiv (.inr v : PublicExteriorSite g)) =
    g.val.rightDegree v at degree
  rw [named,← initialRightSiteArmCount_twice D x v] at degree
  omega

namespace OriginalRightSiteDecoder

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {period phasePeriod : ℕ} {D x v} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "m" => initialRightSiteArmCount D x v
local notation "old" => RightCarryLabel.endsAt divides twoPower (one) m
/-- Helper `interleavedSiteEncoding` of this file. -/
abbrev interleavedSiteEncoding :
    NativeSourceOneEncoding (one) (C.packetAt DL.control old).val :=
  (C.sourceOneRoster DL DR).encoding old

local notation "enc" => interleavedSiteEncoding (DL := DL) (DR := DR) (C := C)
  (divides := divides) (twoPower := twoPower) (x := x) (v := v)
local notation "B" => C.interleavedFullRightBody DL DR divides twoPower (one) m (initialRightSiteArmCount_pos D x v)
local notation "Colour" => Fin q ⊕ Fin q

include F in
/-- The marked entrance state includes the exact chosen field,
every old graded split, and every original signed host leaf. -/
def originalRightInterleavedState :
    MarkedRectangularOperator D.residuePalette Fin.elim0 (B).word 0 (B).currents := by
  let entered := F.paidRightRoot.placed.series ((enc).write.placed.parallel DR.control.wire)
  exact entered.series (B).placed

end OriginalRightSiteDecoder
end SymPlGH.Record
