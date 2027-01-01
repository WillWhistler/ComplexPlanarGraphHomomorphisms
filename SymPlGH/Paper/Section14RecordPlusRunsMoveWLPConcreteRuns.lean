module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeSome
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLink
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCovered

/-!
# The move for one term at an unshaded doubled leaf keeps the runs of the diagram (Lemma 14.11, proof of Lemma 14.23)

Along the records of the row from the record `r` before the move for one term to the record `r'` after it, the
growth, the aligned bigon and the rotated face beyond (`Record.wlpTrackPre_facts`), the emitted vector
(`Record.wlpTrackEmit_link`) and the last rotation of the bigon (`Record.wlpTrackRun_link`) keep the runs of the
diagram, and the bigon merged into the face beyond with the empty leaf tree left out keeps them
(`Record.wlpStep_plusRunInvW_of_run`): `wlpStepRuns_of`, and at the matrix of the datum `concrete_wlpStepRuns`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The move for one term keeps the runs of the diagram** (Lemma 14.11, proof of Lemma 14.23), with the emission
of the kit. -/
theorem wlpStepRuns_of
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hFR : Cat.FlatReach) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    WLPStepRuns Cat K Kt letters ops (leafEmission ops cT dT) := by
  intro r i r' H hP hFC hcov'
  obtain ⟨hr_p, -, -, -, -, -, -, -, -, -, hxR, -, -, -⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  obtain ⟨LE, WE⟩ := Record.wlpTrackEmit_link ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil
    happ H hP hFC hcov' (hFl := hFl) (hFR := hFR)
  obtain ⟨LR, WR⟩ := Record.wlpTrackRun_link ops cT dT WE (hWL _) (hOW _) H.stage H.shape.faces hxR
  exact Record.wlpStep_plusRunInvW_of_run htr hFl hCat hNew hK hWL hOW H WR hcov'
    (LR.plusRunInvW (LE.plusRunInvW hr_p))

section Route

open SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle SymPlGH.Decision.Even.Exist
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

/-- **The move for one term at an unshaded doubled leaf keeps the runs of the diagram at the matrix of the datum**
(Lemma 14.11, proof of Lemma 14.23). -/
theorem concrete_wlpStepRuns (W : RouteWireSystem X) :
    WLPStepRuns (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  wlpStepRuns_of (concreteFormOps X rk) vacScalar routeDecoder (concreteFormOps_rotInv X rk) (recordKit_dim X rk)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X rk)
    (recordKit_bank_letters X rk)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X rk)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
