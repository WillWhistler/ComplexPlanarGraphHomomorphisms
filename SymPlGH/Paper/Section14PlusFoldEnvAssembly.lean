module

public import SymPlGH.Paper.Section14PlusFoldEnvSeams
public import SymPlGH.Paper.Section14PlusFoldEnvSgC
public import SymPlGH.Paper.Section14PlusFoldEnvSgD
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSeg

/-!
# The support of the table of `D⁺` as a fold over the discs, assembled (proof of Lemma 14.36)

The facts of the list of the fold at the layout (`plusLayoutFacts`) with the fields `hRC`, `hRD`, `hclsLen` and
`hdiscLen` given by the layout itself (`plusLayout_RC`, `plusLayout_RD`, `plusLayout_clsLen`, `plusLayout_discLen`):
what remains are, at every key, the identity of the set of the key with the relation of its segment, the lengths the
programs of the segments print, and the needs of the segments (`plusLayoutFold_keys`, `plusTable_14_36_of_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Core (LabelCongruence)
open SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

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

/-! ## The fold from the identities at the keys -/

section Keys

variable {r : ℕ} (Ly : PlusFoldLayout (Input D)) (words : List GroupWordNode)
  (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝)
  (labMap dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r)
  (clsSet : (x : Input D) → Ly.ClsKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)
  (discSet : (x : Input D) → Ly.DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r)
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r))
  (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)
  {NeedC NeedD : (x : Input D) → ℕ → (ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop) → Prop}
  {KeyC KeyD : Type} {keyBitsC : BitEncoding KeyC} {keyBitsD : BitEncoding KeyD}
  (SgC : FoldSegment (InputBits D) φ (plusFoldArity X S) (plusFoldDom X S words)
    (PlusFoldLayout.layoutLab r labMap dirMap) NeedC KeyC keyBitsC)
  (SgD : FoldSegment (InputBits D) φ (plusFoldArity X S) (plusFoldDom X S words)
    (PlusFoldLayout.layoutLab r labMap dirMap) NeedD KeyD keyBitsD)
  (NC ND : Input D → ℕ) (M : ℕ)

/-- The programs of the list at the layout, with the two segments. -/
local notation "𝐏" => plusLayoutPrograms idxP SgC.P SgD.P rootIdxP

/-- The family of the members of the list at the layout. -/
local notation "𝐑" => Ly.layoutRel r (plusFoldDom X S words) labMap clsSet discSet dirMap

/-- **The support of the table of `D⁺` as a fold over the discs** (Lemma 14.36, with Lemma 12.9), from the identities
at the keys: the set of every key of the second part is the relation of the segment of the classes reached at its
position (`hkC`); at every key of the discs the segment of the discs has the set of the key and then its direction
classes (`hkD`, `hkDir`); the segments print as many members as the layout counts (`hlC`, `hlD`) and have their needs
(`hNC`, `hND`); the labels, the root and the support as in `plusLayoutFacts`. -/
def plusLayoutFold_keys (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hr : 0 < r) (hdir : Ly.nDir = r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hNC : ∀ x, NeedC x ((𝐏).segLab x).length (𝐑 x))
    (hND : ∀ x, NeedD x (((𝐏).segLab x).length + ((𝐏).segCls x).length) (𝐑 x))
    (hkC : ∀ x k (hk : k < (Ly.clsKeys x).length), clsSet x (Ly.clsKeys x)[k] = SgC.rel x k)
    (hkD : ∀ x t (ht : t < (Ly.discKeys x).length), SgD.rel x (t * (r + 1)) = discSet x (Ly.discKeys x)[t])
    (hkDir : ∀ x t (ht : t < (Ly.discKeys x).length) c, c < r →
      SgD.rel x (t * (r + 1) + 1 + c) = fun z => discSet x (Ly.discKeys x)[t] z ∧ (dirMap x t z : ℕ) = c)
    (hlC : ∀ x B, (SgC.P.run (x, B)).length = NC x * M) (hkCn : ∀ x, (Ly.clsKeys x).length = NC x * M)
    (hlD : ∀ x B, ∃ (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ),
      SgD.P.run (x, B) = plusDiscBlocks (r := r) B (ND x) pieces dl)
    (hkDn : ∀ x, (Ly.discKeys x).length = ND x)
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    SupportFoldProgram (InputBits D) 𝐝 r φ (plusFoldArity X S) target :=
  have hclsLen : ∀ x, ((𝐏).segCls x).length = (Ly.clsKeys x).length :=
    plusLayout_clsLen idxP SgC.P SgD.P rootIdxP Ly.clsKeys NC M hlC hkCn
  have hdiscLen : ∀ x, ((𝐏).segDisc x).length = (Ly.discKeys x).length * (r + 1) :=
    plusLayout_discLen idxP SgC.P SgD.P rootIdxP Ly.discKeys ND hlD hkDn
  plusLayoutFold X S Ly words φ labMap dirMap clsSet discSet query idxP rootIdxP SgC SgD hmal hfam hr hidx hcong hread
    hNC (plusLayout_RC idxP SgC.P SgD.P rootIdxP Ly (plusFoldDom X S words) labMap dirMap clsSet discSet SgC.rel
      hidx hclsLen hkC)
    hND (plusLayout_RD idxP SgC.P SgD.P rootIdxP Ly (plusFoldDom X S words) labMap dirMap clsSet discSet SgD.rel hdir
      hidx hclsLen hdiscLen hkD hkDir)
    hclsLen (fun x => by rw [hdiscLen x, hdir]) hroot hpos hsupp

/-- **Lemma 14.36 (Support) at the table of `D⁺`, from the identities at the keys**: a polynomial-time program
computing, at every input whose run ends with a closed record, and every closing of its expansion, a witness set of the
support of the table `F`. -/
theorem plusTable_14_36_of_keys [NeZero r] (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hr : 0 < r) (hdir : Ly.nDir = r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hNC : ∀ x, NeedC x ((𝐏).segLab x).length (𝐑 x))
    (hND : ∀ x, NeedD x (((𝐏).segLab x).length + ((𝐏).segCls x).length) (𝐑 x))
    (hkC : ∀ x k (hk : k < (Ly.clsKeys x).length), clsSet x (Ly.clsKeys x)[k] = SgC.rel x k)
    (hkD : ∀ x t (ht : t < (Ly.discKeys x).length), SgD.rel x (t * (r + 1)) = discSet x (Ly.discKeys x)[t])
    (hkDir : ∀ x t (ht : t < (Ly.discKeys x).length) c, c < r →
      SgD.rel x (t * (r + 1) + 1 + c) = fun z => discSet x (Ly.discKeys x)[t] z ∧ (dirMap x t z : ℕ) = c)
    (hlC : ∀ x B, (SgC.P.run (x, B)).length = NC x * M) (hkCn : ∀ x, (Ly.clsKeys x).length = NC x * M)
    (hlD : ∀ x B, ∃ (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ),
      SgD.P.run (x, B) = plusDiscBlocks (r := r) B (ND x) pieces dl)
    (hkDn : ∀ x, (Ly.discKeys x).length = ND x)
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    (hsupp : ∀ x z, plusFoldTable X S x z ≠ 0 ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r' root, (S.pieces.run x).outcome = some (r', root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r') (runText X Cp r') =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r') hE) (witness.run x) :=
  Section14Concrete.plusTable_14_36_of_fold X S hmal
    (plusLayoutFold_keys X S Ly words φ labMap dirMap clsSet discSet query idxP rootIdxP SgC SgD NC ND M hmal hfam hr
      hdir hidx hcong hread hNC hND hkC hkD hkDir hlC hkCn hlD hkDn hroot hpos hsupp)

end Keys

/-! ## The fold from the two segments -/

section Segments

variable {r : ℕ} (Ly : PlusFoldLayout (Input D)) (words : List GroupWordNode)
  (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝)
  (labMap dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r)
  (discSet : (x : Input D) → Ly.DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r)
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r))
  (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)
  {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (codeN : Nm → Fin r) (codeG : G → Fin r)
  (nodesP : Program (Input D) (List NodeC) (InputBits D) (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
  (posNameP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (posBP : Program (Input D × ((ℕ × ℕ) × ℕ)) ℕ
    (prodBitEncoding (InputBits D) (prodBitEncoding (prodBitEncoding NB NB) NB)) NB)
  (offRP offDP : Program ((Input D × ℕ) × Off) Off
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (finTypeBits Off)) (finTypeBits Off))
  (leafP : Program ((Input D × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (finTypeBits (G × Off × Ω × K)))
    (listBitEncoding (finTypeBits Nm)))
  (discP : Program (Input D × ℕ) (FoldDefs r) (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r))
  (ND : Input D → ℕ)
  (Dt : ∀ x, PlusClsData (InputBits D) Ly φ (plusFoldDom X S words) labMap cls station rep codeN codeG nodesP
    posNameP posBP offRP offDP leafP x)

/-- The sets of the keys of the second part, from the strings at every input. -/
local notation "𝐂𝐒" => plusClsSet (InputBits D) Ly φ (plusFoldDom X S words) labMap cls station rep codeN codeG nodesP
  posNameP posBP offRP offDP leafP Dt

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐒" => Ly.layoutRel r (plusFoldDom X S words) labMap 𝐂𝐒 discSet dirMap

/-- The label map of the layout. -/
local notation "𝐋𝐀𝐁" => PlusFoldLayout.layoutLab r labMap dirMap

/-- **The support of the table of `D⁺` as a fold over the discs, from its two segments** (Lemma 14.36, with Lemma
12.9): the segment of the classes reached printed by `clsDefsP` from the data of the strings at every input
(`plusClsSegment`, the sets of its keys `plusClsSet`), and the segment of the discs printed by `discP`, which at the
start of the third part denotes the relations of the layout, has its unions preserved and its fibres on label
congruences, and prints the blocks of `ND x` entries, as many as the keys of the discs; the labels, the root and the
support as in `plusLayoutFacts`. -/
def plusLayoutFold_segments (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (hr : 0 < r) (hdir : Ly.nDir = r)
    (hcodeN : Function.Injective codeN) (hcode : Function.Injective codeG)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a → query.run ((x, i), List.ofFn a) = 𝐋𝐀𝐁 x i a)
    (hden : ∀ x, DenotesAt (plusFoldDom X S words x) (𝐋𝐀𝐁 x) (Ly.discBase r x) (discP.run (x, Ly.discBase r x)) (𝐑𝐒 x))
    (hclosedD : ∀ x B k (h : k < (discP.run (x, B)).length), (discP.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑𝐒 x (Ly.discBase r x + k)))
    (hcongD : ∀ x k (h : k < (discP.run (x, Ly.discBase r x)).length), ∀ ref ∈ (discP.run (x, Ly.discBase r x))[k].2,
      LabelCongruence φ (𝐑𝐒 x ref.1) (𝐋𝐀𝐁 x ref.2.1))
    (hlD : ∀ x B, ∃ (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ),
      discP.run (x, B) = plusDiscBlocks (r := r) B (ND x) pieces dl)
    (hkDn : ∀ x, (Ly.discKeys x).length = ND x)
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    SupportFoldProgram (InputBits D) 𝐝 r φ (plusFoldArity X S) target :=
  let SgC := plusClsSegment (InputBits D) Ly φ (plusFoldDom X S words) 𝐋𝐀𝐁 labMap dirMap discSet cls station rep
    codeN codeG nodesP posNameP posBP offRP offDP leafP Dt hr hcodeN hcode
  let SgD := plusLayoutSegment (InputBits D) Ly φ (plusFoldDom X S words) 𝐋𝐀𝐁 labMap dirMap 𝐂𝐒 discSet
    (fun x => Ly.discBase r x) discP hden hclosedD hcongD
  have hlC : ∀ x B, (SgC.P.run (x, B)).length = (nodesP.run x).length * Fintype.card (G × Off × Ω × K) :=
    fun x B => length_clsDefsP cls station rep (Dt x).F.lm codeN codeG (InputBits D) nodesP posNameP posBP offRP
      offDP leafP x B (Dt x).hleaf
  have hclsLen : ∀ x, ((plusLayoutPrograms idxP SgC.P SgD.P rootIdxP).segCls x).length = (Ly.clsKeys x).length :=
    plusLayout_clsLen idxP SgC.P SgD.P rootIdxP Ly.clsKeys (fun x => (nodesP.run x).length)
      (Fintype.card (G × Off × Ω × K)) hlC (fun x => (Dt x).length_keys)
  plusLayoutFold_keys X S Ly words φ labMap dirMap 𝐂𝐒 discSet query idxP rootIdxP SgC SgD
    (fun x => (nodesP.run x).length) ND (Fintype.card (G × Off × Ω × K)) hmal hfam hr hdir hidx hcong hread
    (fun x => by
      rw [plusLayout_segLab_length idxP SgC.P SgD.P rootIdxP Ly hidx x]
      exact plusClsNeed_layout (InputBits D) Ly φ (plusFoldDom X S words) labMap dirMap discSet cls station rep codeN
        codeG nodesP posNameP posBP offRP offDP leafP Dt x)
    (fun x => by
      rw [plusLayout_segLab_length idxP SgC.P SgD.P rootIdxP Ly hidx x, hclsLen x]
      exact plusLayoutNeed_layout Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒 discSet (fun x => Ly.discBase r x) x)
    (plusClsSegment_rel_key (InputBits D) Ly φ (plusFoldDom X S words) 𝐋𝐀𝐁 labMap dirMap discSet cls station rep
      codeN codeG nodesP posNameP posBP offRP offDP leafP Dt hr hcodeN hcode)
    (fun x t ht => plusLayoutSegment_disc (InputBits D) Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒 discSet hdir
      x t ht)
    (fun x t ht c hc => plusLayoutSegment_dir (InputBits D) Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒 discSet
      hdir x t ht c hc)
    hlC (fun x => (Dt x).length_keys) hlD hkDn hroot hpos hsupp

end Segments

/-! ## Lemma 14.36 from the entries of the discs -/

section Discs

variable {r : ℕ} [NeZero r] (Ly : PlusFoldLayout (Input D)) (words : List GroupWordNode)
  (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝)
  (labMap dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r)
  (discSet : (x : Input D) → Ly.DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r)
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r))
  (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)
  {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (codeN : Nm → Fin r) (codeG : G → Fin r)
  (nodesP : Program (Input D) (List NodeC) (InputBits D) (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
  (posNameP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (posBP : Program (Input D × ((ℕ × ℕ) × ℕ)) ℕ
    (prodBitEncoding (InputBits D) (prodBitEncoding (prodBitEncoding NB NB) NB)) NB)
  (offRP offDP : Program ((Input D × ℕ) × Off) Off
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (finTypeBits Off)) (finTypeBits Off))
  (leafP : Program ((Input D × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (finTypeBits (G × Off × Ω × K)))
    (listBitEncoding (finTypeBits Nm)))
  (Dt : ∀ x, PlusClsData (InputBits D) Ly φ (plusFoldDom X S words) labMap cls station rep codeN codeG nodesP
    posNameP posBP offRP offDP leafP x)
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r) (dir : Fin r → Vf)
  (ents : Input D → List (FoldDiscEntry Sh.count))
  (discP : Program (Input D × ℕ) (FoldDefs r) (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r)
  (val : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Vf)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r)

/-- The sets of the keys of the second part, from the strings at every input. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) Ly φ (plusFoldDom X S words) labMap cls station rep codeN codeG nodesP
  posNameP posBP offRP offDP leafP Dt

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => Ly.layoutRel r (plusFoldDom X S words) labMap 𝐂𝐒𝐃 discSet dirMap

/-- **Lemma 14.36 (Support) at the table of `D⁺`, from the strings and the entries of the discs**: a polynomial-time
program computing, at every input whose run ends with a closed record, and every closing of its expansion, a witness
set of the support of the table `F`. The second part of the list is printed from the data of the strings at every
input (`Dt`); the third part is the part of the discs printed by `discP` from the entries `ents` (`discBlocks`), with
the values `val` of the entries, their choices and the codes of their directions, the facts of
`discBlocks_denotesAt_code` at the relations of the layout, the sets of the keys of the discs the supports of the values
on `Inv`, preserved, and the direction maps the codes, label congruences on them; the labels, the root and the support
as in `plusLayoutFacts`. -/
def plusLayoutFold_discs (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (hr : 0 < r) (hdir : Ly.nDir = r)
    (hcodeN : Function.Injective codeN) (hcode : Function.Injective codeG)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B)
    (hlenK : ∀ x, (Ly.discKeys x).length = (ents x).length)
    (hrow : ∀ x t (ht : t < (ents x).length) (v : ℕ), ∀ p ∈ (ents x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v < r,
      (ents x)[t].2.1 + v < Ly.discBase r x)
    (hlen : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v : Fin r,
      ((ents x)[t].row v).length = Sh.holes (ents x)[t].1 v)
    (hval : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ z, plusFoldDom X S words x z →
      ∃ c : Kf, c ≠ 0 ∧ val x t z =
        c • Sh.map (ents x)[t].1 (choice x t z) (fun j => val x (((ents x)[t].row (choice x t z)).getD j 0) z))
    (hcodeD : ∀ x, ∀ t < (ents x).length, ∀ z, plusFoldDom X S words x z → val x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ val x t z = c • dir (code x t z))
    (hchoice : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ (v : Fin r) z,
      𝐑𝐃 x ((ents x)[t].2.1 + v) z ↔ plusFoldDom X S words x z ∧ choice x t z = v)
    (hgiven : ∀ x t (ht : t < (ents x).length) pcs, (ents x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ val x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hset : ∀ x t (ht : t < (Ly.discKeys x).length) z,
      discSet x (Ly.discKeys x)[t] z ↔ plusFoldDom X S words x z ∧ val x t z ≠ 0)
    (hdirmap : ∀ x, ∀ t < (ents x).length, ∀ z, plusFoldDom X S words x z → val x t z ≠ 0 →
      dirMap x t z = code x t z)
    (hpresD : ∀ x t (ht : t < (Ly.discKeys x).length), PreservesRelation φ (discSet x (Ly.discKeys x)[t]))
    (hcongD : ∀ x t (ht : t < (Ly.discKeys x).length),
      LabelCongruence φ (discSet x (Ly.discKeys x)[t]) (dirMap x t))
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    SupportFoldProgram (InputBits D) 𝐝 r φ (plusFoldArity X S) target :=
    (plusLayoutFold_segments X S Ly words φ labMap dirMap discSet query idxP rootIdxP cls station rep codeN codeG
      nodesP posNameP posBP offRP offDP leafP discP (fun x => (ents x).length) Dt hmal hfam hr hdir hcodeN hcode hidx
      hcong hread
      (fun x => by
        rw [hP x]
        exact plusDiscSeg_denotesAt Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒𝐃 discSet Sh dir ents hdir x
          (choice x) (val x) (code x) (hlenK x) (hrow x) (hloc x) (hlen x) (hval x) (hcodeD x) (hchoice x)
          (hgiven x) (hset x) (hdirmap x))
      (plusDiscSeg_closed (InputBits D) Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒𝐃 discSet Sh dir ents discP hdir hP
        hlenK hpresD)
      (plusDiscSeg_cong (InputBits D) Ly (plusFoldDom X S words) labMap dirMap 𝐂𝐒𝐃 discSet Sh dir ents discP hdir hP
        hlenK hcongD)
      (plusDiscSeg_blocks (InputBits D) Sh dir ents discP hP) hlenK hroot hpos hsupp)

end Discs

/-! ## The inputs without a closed text -/

/-- **At an input without a closed text** the table has no positions and the domain is the whole (one-point) set of
its tuples. -/
theorem plusFoldDom_of_text_none (words : List GroupWordNode) {x : Input D} (h : plusFoldText X S x = none) :
    plusFoldArity X S x = 0 ∧ ∀ z, plusFoldDom X S words x z := by
  have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), o = none →
      plusTextArity X o = 0 ∧ ∀ z, plusTextDom X words o z := by
    rintro o rfl
    exact ⟨rfl, fun _ => trivial⟩
  exact key _ h

end SymPlGH.Paper.Section14Record
