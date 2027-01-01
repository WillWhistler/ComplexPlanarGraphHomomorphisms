module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWBTermVacSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpec
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClear

/-!
# The unshaded bigon keeps the sides of the maps of the rotations at the matrix of the datum (Theorem 14.10)

With the clearing `Record.wbClearRec`, the vacuum step `Record.vacRec`, the host visit `Record.visitRec` and the
merge with the dead root closed `Record.mergeCloseRoot`, each keeping the sides of the maps of the rotations
(`wbClearRotSpec_holds`, `wbVacRotSpec_holds`, `wbVisitRotSpec_holds`, `wbMergeRotSpec_holds`), the unshaded bigon
keeps them (`concrete_unshadedBigon_rotSides`), from the clearing on records (`WBClearSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- **The unshaded bigon at the matrix of the datum keeps the sides of the maps of the rotations** (Theorem 14.10 with
Lemma 14.23), from the clearing on records. -/
theorem concrete_unshadedBigon_rotSides (W : RouteWireSystem X)
    (hclear : WBClearSpec (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (concreteFormOps X r) (Record.wbClearRec (concreteFormOps X r))) :
    MoveSpecRotSides D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i;
          (fun vis s j => s.mergeCloseRoot (concreteFormOps X r) j vis) (v.hasQ i)
            (Record.visitRec (concreteFormOps X r) v i) i) normRec) :=
  ubOp_moveSpecRotSides D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
    (routeBanks X).vac (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (fun s => wbVisitOutShape (concreteKt X) (routeBanks X).vac s)
    (Record.wbClearRec (concreteFormOps X r)) (Record.vacRec (concreteFormOps X r))
    (Record.visitRec (concreteFormOps X r)) (fun vis s j => s.mergeCloseRoot (concreteFormOps X r) j vis)
    (concreteFormOps X r) hclear
    (wbVacSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (wbVisitSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
    (wbClearRotSpec_holds (concreteFormOps X r) (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (wbVacRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (wbVisitRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (wbMergeRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r) _)
    (kitLaws W (routeBlocks X)) (kit_letters_dim_pos (routeBlocks X)) (whiteLaws (routeBanks X))
    (recordKit_detachedLocal X r) (recordKit_bank_letters X r) (concreteFormOps_rotInv X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    fun N _ => recordKit_base_vac X r N

end Route

end SymPlGH.Paper.Section14Record
