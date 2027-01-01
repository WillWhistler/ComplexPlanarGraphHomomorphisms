module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredNodes
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordShadedLeafRouteBoxes
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredBeyond
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameFlatD
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The move for one term at an unshaded doubled leaf keeps the record covered, on its context
(Lemma 14.11, proof of Lemma 14.23)

On the context of the move for one term at an unshaded doubled leaf (`WLPStepCtx`), with the emission of the kit
`leafEmission`, the record after the move is covered by the catalogue (`wlpStepCovered_of`, from `wlpStep_covered`),
and so at the matrix of the datum (`concrete_wlpStepCovered`). From the record with the emitted vector, whose facts
of the row of the runs give the cover of its faces (`Record.wlpTrackRun_wrapFacts`), the record after the move keeps
the cover of the faces (`wlpStepFaceCover_of`, from `Record.wlpStep_faceCover_of_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Covered

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The move for one term keeps the record covered** (Lemma 14.11, proof of Lemma 14.23), with the emission of
the kit. -/
theorem wlpStepCovered_of {Kt' : OpenKit}
    (ops : KitFormOps K Kt' letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    (hCat : Cat.FlatRename) (hK : K.DetachedLocal) :
    WLPStepCovered Cat K Kt letters ops (leafEmission ops cT dT) :=
  fun _ _ _ H hP _ => wlpStep_covered ops hrc hFC hCat hK cT dT H.stage H.step H.stage' hP.covered

end Covered

section FaceCover

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The move for one term keeps the cover of the faces** (Lemma 14.11, proof of Lemma 14.23), with the emission of
the kit. -/
theorem wlpStepFaceCover_of
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hinv : ops.rotInv = true) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    WLPStepFaceCover Cat K Kt letters ops (leafEmission ops cT dT) := by
  intro r₁ i r' H hP hFC hP'
  have hW := Record.wlpTrackRun_wrapFacts ops cT dT hinv hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ
    H hP hFC hP'.covered
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp H.step
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_fields hR
  exact Record.wlpStep_faceCover_of_run H.stage H.shape hR hs H.stage' (hWL _) (hOW _) hP'.covered hW.cover

end FaceCover

section Route

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The move for one term at an unshaded doubled leaf keeps the record covered at the matrix of the datum**
(Lemma 14.11, proof of Lemma 14.23). -/
theorem concrete_wlpStepCovered :
    WLPStepCovered (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  wlpStepCovered_of (concreteFormOps X rk) vacScalar routeDecoder (concreteCat_rotCovered' X rk)
    (concreteCat_formsCovered X rk) (concreteCat_flatRename X) (recordKit_detachedLocal X rk)

/-- **The move for one term at an unshaded doubled leaf keeps the cover of the faces at the matrix of the datum**
(Lemma 14.11, proof of Lemma 14.23). -/
theorem concrete_wlpStepFaceCover (W : RouteWireSystem X) :
    WLPStepFaceCover (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  wlpStepFaceCover_of (concreteFormOps X rk) vacScalar routeDecoder (recordKit_dim X rk)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X rk)
    (recordKit_bank_letters X rk)
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X rk)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
    (concreteFormOps_rotInv X rk) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
