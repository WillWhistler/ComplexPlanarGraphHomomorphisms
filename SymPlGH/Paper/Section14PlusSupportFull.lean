module

public import SymPlGH.Paper.Section14PlusFoldEnvPlus
public import SymPlGH.Paper.Section14PlusSupportFold

/-!
# Lemma 14.36 (Support) at the table of `D⁺` at every even datum of finite raw type

* `plusFoldLayoutAt`: the layout of the list of the fold over the discs of `D⁺` at given keys, with as many direction
  codes as labels (`nDir = r`).
* `PlusFoldSeams`: the parts of the fold over the discs at the layout (the operation `φ`, the maps of the labels and the
  directions, the sets of the second and third parts with their segments and programs, and the facts of
  `plusTable_14_36_of_layout`).
* `Section14Concrete.plusTable_14_36_of_seams`: Lemma 14.36 at the table of `D⁺` from the parts.
* `lemma_14_36_plus_full`: Lemma 14.36 at every even datum of finite raw type, along the run of Lemma 14.23, for every
  entrance and wire system of the replica of order one at roots, from the parts at every wire system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Core (LabelCongruence)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **The layout of the fold over the discs of `D⁺`** at the keys of the three parts of the inputs, with as many
direction codes as labels. -/
def plusFoldLayoutAt {Context : Type} (LabKey ClsKey DiscKey : Type) (labKeys : Context → List LabKey)
    (clsKeys : Context → List ClsKey) (discKeys : Context → List DiscKey) (labCode : LabKey → ℕ)
    (rootPos : Context → ℕ) (r : ℕ) : PlusFoldLayout Context where
  LabKey := LabKey
  ClsKey := ClsKey
  DiscKey := DiscKey
  labKeys := labKeys
  clsKeys := clsKeys
  discKeys := discKeys
  labCode := labCode
  nDir := r
  rootPos := rootPos

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- **The parts of the fold over the discs of `D⁺`** (the proof of Lemma 14.36): a Mal'tsev operation `φ` preserving the
supports of the family, the layout at the keys of the inputs with `r` labels and directions, the maps of the labels and
the directions with their query, the sets of the second and the third part with their segments and the programs of the
labels and the root; and the facts of `plusTable_14_36_of_layout`. -/
structure PlusFoldSeams where
  r : ℕ
  r_pos : 0 < r
  φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝
  hmal : IsMalTsev φ
  hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ
  LabKey : Type
  ClsKey : Type
  DiscKey : Type
  labKeys : Input D → List LabKey
  clsKeys : Input D → List ClsKey
  discKeys : Input D → List DiscKey
  labCode : LabKey → ℕ
  rootPos : Input D → ℕ
  words : List GroupWordNode
  labMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r
  dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r
  clsSet : (x : Input D) → ClsKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop
  discSet : (x : Input D) → DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop
  query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r)
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r)
  idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding)
  rootIdxP : Program (Input D) ℕ (InputBits D) NB
  NeedC : (x : Input D) → ℕ → (ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop) → Prop
  NeedD : (x : Input D) → ℕ → (ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop) → Prop
  KeyC : Type
  KeyD : Type
  keyBitsC : BitEncoding KeyC
  keyBitsD : BitEncoding KeyD
  SgC : FoldSegment (InputBits D) φ (plusFoldArity X S) (plusFoldDom X S words)
    (PlusFoldLayout.layoutLab r labMap dirMap) NeedC KeyC keyBitsC
  SgD : FoldSegment (InputBits D) φ (plusFoldArity X S) (plusFoldDom X S words)
    (PlusFoldLayout.layoutLab r labMap dirMap) NeedD KeyD keyBitsD
  hidx : ∀ x, idxP.run x =
    ((plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).labKeys x).map
      fun k => 2 * (plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).labCode k
  hcong : ∀ x, ∀ k ∈ labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (labCode k))
  hread : ∀ x i a, plusFoldDom X S words x a →
    query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a
  hNC : ∀ x, NeedC x ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segLab x).length
    ((plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).layoutRel r
      (plusFoldDom X S words) labMap clsSet discSet dirMap x)
  hRC : ∀ x, ∀ k < ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segCls x).length,
    (plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).layoutRel r
      (plusFoldDom X S words) labMap clsSet discSet dirMap x
        (((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segLab x).length + k) = SgC.rel x k
  hND : ∀ x, NeedD x (((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segLab x).length +
      ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segCls x).length)
    ((plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).layoutRel r
      (plusFoldDom X S words) labMap clsSet discSet dirMap x)
  hRD : ∀ x, ∀ k < ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segDisc x).length,
    (plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).layoutRel r
      (plusFoldDom X S words) labMap clsSet discSet dirMap x
        (((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segLab x).length +
          ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segCls x).length + k) = SgD.rel x k
  hclsLen : ∀ x, ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segCls x).length = (clsKeys x).length
  hdiscLen : ∀ x, ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segDisc x).length = (discKeys x).length * (r + 1)
  hroot : ∀ x, rootIdxP.run x =
    (plusFoldLayoutAt LabKey ClsKey DiscKey labKeys clsKeys discKeys labCode rootPos r).rootIdx r x
  hpos : ∀ x, rootPos x < (discKeys x).length
  hsupp : ∀ x z, plusFoldTable X S x z ≠ 0 ↔ discSet x ((discKeys x)[rootPos x]'(hpos x)) z

/-- **Lemma 14.36 (Support) at the table of `D⁺`, from the parts of the fold over the discs**: a polynomial-time
program computing, at every input whose run ends with a closed record, and every closing of its expansion, a witness
set of the support of the table `F`. -/
theorem Section14Concrete.plusTable_14_36_of_seams (Z : PlusFoldSeams X S) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r' root, (S.pieces.run x).outcome = some (r', root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r') (runText X Cp r') =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r') hE) (witness.run x) := by
  haveI : NeZero Z.r := ⟨Z.r_pos.ne'⟩
  exact plusTable_14_36_of_layout X S
    (plusFoldLayoutAt Z.LabKey Z.ClsKey Z.DiscKey Z.labKeys Z.clsKeys Z.discKeys Z.labCode Z.rootPos Z.r)
    Z.words Z.φ Z.labMap Z.dirMap Z.clsSet Z.discSet Z.query Z.idxP Z.rootIdxP Z.SgC Z.SgD Z.hmal Z.hfam Z.r_pos
    Z.hidx Z.hcong Z.hread Z.hNC Z.hRC Z.hND Z.hRD Z.hclsLen Z.hdiscLen Z.hroot Z.hpos Z.hsupp

/-! ## Lemma 14.36 at every even datum of finite raw type -/

section Printed

open SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
  (hraw : Cy.HasFiniteRawType)
  (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1))

/-- **Lemma 14.36 (Support)** (`lemm:14.Support`) at every even datum of finite raw type, along the run of Lemma
14.23, for every entrance and wire system of the replica of order one at roots, from the parts of the fold over the
discs at every wire system: a polynomial-time program computes, for every instance `x` whose run ends at a closed
record, a witness set of the support of the table `F` of the expansion `D⁺` of the record. -/
theorem lemma_14_36_plus_full
    (seams : letI := E.nonempty
      ∀ W : RouteWireSystem E.X, PlusFoldSeams E.X (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ witness : Program (Input D)
          (List Unit × List (List (Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth)))
          (InputBits D) (physicalTypeSearchSourceEncoding (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
        ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
          ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
            (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
              (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                some (⟨[], [], E'⟩, ps)),
            IsSupportWitness (routeLetters E.X).K (plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE)
              (witness.run x) := by
  let _ := E.nonempty
  intro W
  obtain ⟨w, hw⟩ := Section14Concrete.plusTable_14_36_of_seams E.X _ (seams W)
  exact ⟨w.comp (D.replicaOneConnectedProgram (Cy.rootCoefficients 1)),
    fun x r' root hout E' ps hE => hw _ r' root hout hE⟩

end Printed

end SymPlGH.Paper.Section14Record
