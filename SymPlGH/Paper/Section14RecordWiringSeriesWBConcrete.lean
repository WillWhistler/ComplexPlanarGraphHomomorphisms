module

public import SymPlGH.Paper.Section14RecordWiringSeriesMoveOcc
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# The unshaded bigon at the matrix of the datum is a row of steps of the wiring record (Lemma 14.39 (b), (d))

At the matrix of the datum the clearing, the vacuum step, the host visit, the merge and the normal form of the trees
keep the occurrences of the old nodes; so the unshaded bigon does (`concrete_ubOcc`), and it is a row of steps of the
wiring record along the run of Lemma 14.23 (`concrete_ubSeries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}


/-- **The unshaded bigon keeps the occurrences of the old nodes** at the matrix of the datum. -/
theorem concrete_ubOcc (W : RouteWireSystem X)
    (hclearP : WBClearPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (Record.wbClearRec (concreteFormOps X r)))
    (hvacP : WBVacPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (routeBanks X).vac
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (wbTermOf (recordKit X r) (recordKit X r).wire) (Record.vacRec (concreteFormOps X r)))
    (hvisP : WBVisitPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) (routeBanks X).vac
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (Record.visitRec (concreteFormOps X r)))
    (hGA : ∀ (r₀ : Record) (i : ℕ) (vis : Bool), StageInv (recordKit X r) (routeBlocks X).letters r₀ →
      r₀.FormsSound (recordKit X r) (concreteKt X) → MergeContentShape r₀ i vis → MergeTreeShape r₀ i vis →
      PlusInv (concreteCat X) (recordKit X r) r₀ ∧ FaceCover (concreteCat X) (recordKit X r) r₀ → Record.GatherRunsAt (concreteCat X) (recordKit X r) (r₀.mergeOp i vis (concreteFormOps X r))) :
    MoveSpecOcc (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedBigon
      (ubOp (Record.wbClearRec (concreteFormOps X r))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X r) r₀ i
          (Record.visitRec (concreteFormOps X r) v i).mergeCloseRoot (concreteFormOps X r) i (v.hasQ i))
        normRec) :=
  ubOp_moveSpecOcc (D := D) (Cat := concreteCat X) (vac := (routeBanks X).vac)
    (hclearO := wbClearOcc_rec (concreteFormOps X r)
      (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
      (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
      (concreteCat_rotCovered' X r) (plusCatalogue_lettersSpelled X)
      (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
      (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
      (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (hvacO := wbVacOcc_of_at (concreteFormOps X r)
      (vacOccAt_of (vac := (routeBanks X).vac) (concreteFormOps X r) (concreteFormOps_rotInv X r)
        (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
        (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
        (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X r)
        (concreteCat_formsCovered X r) (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
        (plusCatalogue_lettersSpelled X)
        (fun b s hb => by
          show ((routeBlocks X).wl b).length = 1
          rw [(routeBanks X).bankWord s b (recordKit_bank_iff.1 hb)]
          rfl)
        (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))))
    (hvisO := wbVisitOcc_visitRec (concreteFormOps X r) (concreteFormOps_rotInv X r) (concreteCat_rotCovered' X r)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
      (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)))
    (hmerO := wbMergeOcc_mergeCloseRoot (concreteFormOps X r) (concreteFormOps_rotInv X r)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)))
    (hnormO := normRecOcc_normRec _ _ _ _ _ _)
    (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
    (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
    (visitR := Record.visitRec (concreteFormOps X r))
    (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
    (hF := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (ops₀ := concreteFormOps X r)
    (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r)) (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
    (hvac := wbVacSpec_holds _ (concreteFormOps_rotInv X r)) (hvis := wbVisitSpec_holds _ (concreteFormOps_rotInv X r))
    (hmer := wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X r)) (hone := wbOneTerm _ _ _ _ _ _ _)
    (hclearR := wbClearRotSpec_holds (concreteFormOps X r) (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
    (hvacR := wbVacRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (hvisR := wbVisitRotSpec_holds (concreteFormOps X r) (concreteFormOps_rotInv X r))
    (hclean := fun s => clean_clean₃ (concreteKt X) s.strip) (laws := kitLaws W (routeBlocks X))
    (hdimpos := kit_letters_dim_pos (routeBlocks X)) (wl := whiteLaws (routeBanks X))
    (hrot := concreteFormOps_rotInv X r) (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩)
    (hmc := recordKit_mapClosure X r) (hK := recordKit_detachedLocal X r) (hbl := recordKit_bank_letters X r)
    (hbase := fun N _ => recordKit_base_vac X r N) (hclearP := hclearP) (hvacP := hvacP) (hvisP := hvisP)
    (hmerP := wbMergePlusCover_mergeCloseRoot_forms (concreteFormOps X r) (concreteFormOps_rotInv X r)
      (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
      (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X r)
      concreteCat_gatherCovered'
      (fun _ _ _ hS hFs hsh ht hSR hP => Record.plusRunInvW_mergeCloseRoot
        (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) (recordKit_dim X r)
        ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (concreteFormOps X r)
        (concreteFormOps_rotInv X r) (recordKit_mapClosure X r) (recordKit_bank_letters X r)
        (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
        (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
        (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r) hS hFs hsh ht hSR hP)
      (plusCatalogue_lettersSpelled X) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
      (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)) hGA)
    (hnormP := normRecPlusCover_normRec _ _ _ _ _ _)
    (hclearT := fun r₀ i h => TgtGrow.shape (wbClearRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hvacT := fun r₀ i h => TgtGrow.shape (vacRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hvisT := fun r₀ i h => TgtGrow.shape (visitRec_tgtGrow (concreteFormOps X r) r₀ i) h)
    (hr := ubOp_moveSpecReadouts (D := D) (Cat := concreteCat X) (vac := (routeBanks X).vac)
      (clean := fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (VOut := wbVisitOutShape (concreteKt X) (routeBanks X).vac)
      (clear := Record.wbClearRec (concreteFormOps X r)) (vacR := Record.vacRec (concreteFormOps X r))
      (visitR := Record.visitRec (concreteFormOps X r))
      (mergeR := fun vis r₀ i => r₀.mergeCloseRoot (concreteFormOps X r) i vis) (normRec := normRec)
      (ops₀ := concreteFormOps X r) (hclear := wbClearSpec_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r)) (hdf := wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X)))
      (hvac := wbVacSpec_holds _ (concreteFormOps_rotInv X r))
      (hvis := wbVisitSpec_holds _ (concreteFormOps_rotInv X r))
      (hmer := wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X r)) (laws := kitLaws W (routeBlocks X))
      (hdimpos := kit_letters_dim_pos (routeBlocks X)) (wl := whiteLaws (routeBanks X))
      (hrot := concreteFormOps_rotInv X r)
      (PL := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩) (hmc := recordKit_mapClosure X r)
      (hK := recordKit_detachedLocal X r) (hbl := recordKit_bank_letters X r)
      (hbase := fun N _ => recordKit_base_vac X r N)
      (hclearR := wbClearReadouts_rec _ (recordKit_detachedLocal X r) (recordKit_bank_letters X r))
      (hvacR := wbVacReadouts_vacRec _ _ _ (concreteFormOps X r))
      (hvisR := wbVisitReadouts_visitRec _ _ _ (concreteFormOps X r))
      (hmerR := wbMergeReadouts_mergeCloseRoot _) (hnormR := normRecReadouts_normRec))

end Route

section Final

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **At the matrix of the datum the unshaded bigon is a row of steps of the wiring record** (Lemma 14.39 (b), (d),
along the run of Lemma 14.23). -/
theorem concrete_ubSeries (W : RouteWireSystem X) :
    MoveSpecSeries (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedBigon (concreteOp X W Cp.tagPeriod .unshadedBigon) :=
  moveSpecSeries_of_occ (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (concrete_unshadedBigon W (wbVisitOutShape (concreteKt X) (routeBanks X).vac)
      (Record.wbClearRec (concreteFormOps X Cp.tagPeriod)) (Record.vacRec (concreteFormOps X Cp.tagPeriod))
      (Record.visitRec (concreteFormOps X Cp.tagPeriod))
      (fun vis r i => r.mergeCloseRoot (concreteFormOps X Cp.tagPeriod) i vis)
      (wbClearSpec_rec _ (recordKit_detachedLocal X Cp.tagPeriod) (recordKit_bank_letters X Cp.tagPeriod))
      (wbVacSpec_holds _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbVisitSpec_holds _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbMergeSpec_mergeCloseRoot _ (concreteFormOps_rotInv X Cp.tagPeriod))
      (wbOneTerm _ _ _ _ _ _ _) (concrete_ubOp_depths X Cp.tagPeriod W))
    (concrete_ubPlusN W (concrete_wbClearPlusCover X Cp.tagPeriod) (concrete_wbVacPlusCover X Cp)
      (concrete_wbVisitPlusCover Cp.tagPeriod) (concrete_ubMergeGatherRuns (W := W) (r := Cp.tagPeriod)))
    (concrete_ubOcc W (concrete_wbClearPlusCover X Cp.tagPeriod) (concrete_wbVacPlusCover X Cp)
      (concrete_wbVisitPlusCover Cp.tagPeriod) (concrete_ubMergeGatherRuns (W := W) (r := Cp.tagPeriod)))

end Final

end SymPlGH.Paper.Section14Record
