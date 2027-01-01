module

public import SymPlGH.Paper.Section14PlusFoldDomain
public import SymPlGH.Paper.Section14PlusFoldBridge
public import SymPlGH.Paper.Section14PlusFoldLayout
public import SymPlGH.Paper.Section14PlusFoldLabelsSeg

/-!
# The fold over the discs of the expansion at the layout of its list (proof of Lemma 14.36)

The programs of the list of the fold over the discs at the inputs (`plusLayoutPrograms`): the environment is the
input; the first part is `Inv` with the sets of the values of the maps of the label keys (`labDefsP` on the list of
their labels); the second and the third part are the programs of two segments of definitions, at the second part the
sets of the classes reached by the strings and at the third the sets of the discs with their direction classes; the
root is read at the index of the set of the root at the base point.

At the layout of the list (`PlusFoldLayout`), with the family `layoutRel` of its members and the labels
`layoutLab` (the maps of the label keys at the even labels `2 · labCode k`, the directions at the odd ones), the facts
of the list (`PlusDiscFoldFacts`) at the domain `Inv` of the inputs (`plusFoldDom`, with its frame program
`plusFoldDomP`) and the support of the table `F` of the inputs follow (`plusLayoutFacts`) from: the labels of the
first part listed in the order of the label keys, the maps being label congruences on `Inv` read by the query on it;
the needs and relations of the two segments at their indices in the list, with the lengths of their parts; the index of
the root, at a key of the discs whose set is the support of `F`. Then the support of `F` is a fold
(`plusLayoutFold`), and Lemma 14.36 at the table of `D⁺` follows (`plusTable_14_36_of_layout`).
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

/-! ## The programs at the layout -/

section Programs

variable {r : ℕ}

/-- **The programs of the list of the fold over the discs at the inputs** (Lemma 14.36): the input as the
environment; `Inv` and the sets of the values of the maps of the labels listed by `idxP`; the programs of the second
and the third part at their indices; the index of the root. -/
def plusLayoutPrograms (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
    (clsP discP : Program (Input D × ℕ) (FoldDefs r) (prodBitEncoding (InputBits D) NB) (foldDefsBits r))
    (rootIdxP : Program (Input D) ℕ (InputBits D) NB) :
    PlusDiscFoldPrograms (InputBits D) r (InputBits D) where
  envProgram := Program.identity _
  labP := labDefsP r idxP
  clsP := clsP
  discP := discP
  rootIdxP := rootIdxP

variable (idxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding))
  (clsP discP : Program (Input D × ℕ) (FoldDefs r) (prodBitEncoding (InputBits D) NB) (foldDefsBits r))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_segLab (x : Input D) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).segLab x = labDefs r (idxP.run x) := by
  simp only [PlusDiscFoldPrograms.segLab, plusLayoutPrograms, Program.identity_run, labDefsP_run]

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_cls (x : Input D) (B : ℕ) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).clsP.run
      ((plusLayoutPrograms idxP clsP discP rootIdxP).envProgram.run x, B) = clsP.run (x, B) := by
  simp only [plusLayoutPrograms, Program.identity_run]

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_disc (x : Input D) (B : ℕ) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).discP.run
      ((plusLayoutPrograms idxP clsP discP rootIdxP).envProgram.run x, B) = discP.run (x, B) := by
  simp only [plusLayoutPrograms, Program.identity_run]

omit [Nonempty (Fin q)] in
theorem plusLayoutPrograms_rootIdx (x : Input D) :
    (plusLayoutPrograms idxP clsP discP rootIdxP).rootIdx x = rootIdxP.run x := by
  simp only [PlusDiscFoldPrograms.rootIdx, plusLayoutPrograms, Program.identity_run]

end Programs

/-! ## The facts at the layout -/

section Facts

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

/-- The programs of the list at the layout, with the two segments. -/
local notation "𝐏" => plusLayoutPrograms idxP SgC.P SgD.P rootIdxP

/-- The family of the members of the list at the layout. -/
local notation "𝐑" => Ly.layoutRel r (plusFoldDom X S words) labMap clsSet discSet dirMap

/-- The label `2 c` of the layout is the map `c` of the first part. -/
theorem layoutLab_two_mul (x : Input D) (c : ℕ) :
    PlusFoldLayout.layoutLab r labMap dirMap x (2 * c) = labMap x c := by
  simp [PlusFoldLayout.layoutLab]

/-- **The facts of the list of the fold over the discs at the layout** (Lemma 14.36). From:
* `hr`: at least one value of the labels;
* `hidx`: the labels of the first part, the labels `2 · labCode k` of the label keys in their order;
* `hcong`, `hread`: every map of a label key a label congruence on `Inv`, read by the query on `Inv`;
* `hNC`, `hRC`, `hND`, `hRD`: the needs of the two segments at their indices, and the members of the list there their
  relations;
* `hclsLen`, `hdiscLen`: the lengths of the second and the third part, as the layout counts them;
* `hroot`, `hpos`, `hsupp`: the index of the root at the position of a key of the discs, whose set is the support of
  the table `F`. -/
theorem plusLayoutFacts (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hr : 0 < r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hNC : ∀ x, NeedC x ((𝐏).segLab x).length (𝐑 x))
    (hRC : ∀ x, ∀ k < ((𝐏).segCls x).length, 𝐑 x (((𝐏).segLab x).length + k) = SgC.rel x k)
    (hND : ∀ x, NeedD x (((𝐏).segLab x).length + ((𝐏).segCls x).length) (𝐑 x))
    (hRD : ∀ x, ∀ k < ((𝐏).segDisc x).length,
      𝐑 x (((𝐏).segLab x).length + ((𝐏).segCls x).length + k) = SgD.rel x k)
    (hclsLen : ∀ x, ((𝐏).segCls x).length = (Ly.clsKeys x).length)
    (hdiscLen : ∀ x, ((𝐏).segDisc x).length = (Ly.discKeys x).length * (Ly.nDir + 1))
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    PlusDiscFoldFacts φ (𝐏) (plusFoldDom X S words) (PlusFoldLayout.layoutLab r labMap dirMap) query (plusFoldDomP X S φ) (𝐑)
      target := by
  have hlen : ∀ x, ((𝐏).segLab x).length = Ly.clsBase r x := by
    intro x
    rw [plusLayoutPrograms_segLab, length_labDefs, hidx x, List.length_map]
    rfl
  have h0 : ∀ x z, 𝐑 x 0 z ↔ plusFoldDom X S words x z := by
    intro x z
    rw [Ly.layoutRel_zero]
  have hC := FoldSegment.cls_facts (𝐏) SgC (plusLayoutPrograms_cls idxP SgC.P SgD.P rootIdxP) (𝐑) hNC hRC
  have hD := FoldSegment.disc_facts (𝐏) SgD (plusLayoutPrograms_disc idxP SgC.P SgD.P rootIdxP) (𝐑) hND hRD
  refine ⟨plusFoldDomP_for X S hmal hfam words, plusFoldDom_preserved X S hmal hfam words, hread, fun x => ?_,
    hC.1, hD.1, fun x i h hn => ?_, hC.2.1, hD.2.1, fun x i h ref href => ?_, hC.2.2, hD.2.2, fun x => ?_,
    fun x z => ?_⟩
  · rw [plusLayoutPrograms_segLab]
    refine labDefs_denotesAt (idxP.run x) (plusFoldDom X S words x) (PlusFoldLayout.layoutLab r labMap dirMap x) (𝐑 x) (h0 x) ?_
    intro i hi v z
    have hi' : i < (Ly.labKeys x).length := by rw [hidx x, List.length_map] at hi; exact hi
    have hget : (idxP.run x)[i] = 2 * Ly.labCode (Ly.labKeys x)[i] := by simp [hidx x]
    have e : labFibreIdx r i v = Ly.labIdx r x i v := by
      simp only [labFibreIdx, PlusFoldLayout.labIdx, Nat.mul_zero, Nat.zero_add]
      omega
    rw [hget, layoutLab_two_mul, e, Ly.layoutRel_lab r hr x hi' v.isLt, h0 x z, Fin.ext_iff]
  · revert h hn
    rw [plusLayoutPrograms_segLab]
    intro h hn
    have := labDefs_closed (idxP.run x) φ (plusFoldDom X S words x) (𝐑 x) (h0 x) (plusFoldDom_preserved X S hmal hfam words x)
      i h hn
    rwa [Nat.zero_add] at this
  · revert h href
    rw [plusLayoutPrograms_segLab]
    intro h href
    refine labDefs_congruent (idxP.run x) φ (plusFoldDom X S words x) (PlusFoldLayout.layoutLab r labMap dirMap x) (𝐑 x) (h0 x) ?_ i h ref
      href
    intro ℓ hℓ
    rw [hidx x, List.mem_map] at hℓ
    obtain ⟨k, hk, rfl⟩ := hℓ
    rw [show PlusFoldLayout.layoutLab r labMap dirMap x (2 * Ly.labCode k) = labMap x (Ly.labCode k) from
      layoutLab_two_mul X S labMap dirMap x _]
    exact hcong x k hk
  · rw [plusLayoutPrograms_rootIdx, hroot x, PlusDiscFoldPrograms.length_beforeRoot, hlen x, hclsLen x, hdiscLen x]
    have h1 : Ly.rootPos x * (Ly.nDir + 1) < (Ly.discKeys x).length * (Ly.nDir + 1) :=
      Nat.mul_lt_mul_of_pos_right (hpos x) (Nat.succ_pos _)
    simp only [PlusFoldLayout.rootIdx, PlusFoldLayout.discIdx, PlusFoldLayout.discBase]
    omega
  · rw [plusLayoutPrograms_rootIdx, hroot x, PlusFoldLayout.rootIdx, Ly.layoutRel_disc r x (hpos x)]
    exact hsupp x z

/-- **The support of the table of `D⁺` as a fold over the discs at the layout** (Lemma 14.36, with Lemma 12.9). -/
def plusLayoutFold (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hr : 0 < r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hNC : ∀ x, NeedC x ((𝐏).segLab x).length (𝐑 x))
    (hRC : ∀ x, ∀ k < ((𝐏).segCls x).length, 𝐑 x (((𝐏).segLab x).length + k) = SgC.rel x k)
    (hND : ∀ x, NeedD x (((𝐏).segLab x).length + ((𝐏).segCls x).length) (𝐑 x))
    (hRD : ∀ x, ∀ k < ((𝐏).segDisc x).length,
      𝐑 x (((𝐏).segLab x).length + ((𝐏).segCls x).length + k) = SgD.rel x k)
    (hclsLen : ∀ x, ((𝐏).segCls x).length = (Ly.clsKeys x).length)
    (hdiscLen : ∀ x, ((𝐏).segDisc x).length = (Ly.discKeys x).length * (Ly.nDir + 1))
    (hroot : ∀ x, rootIdxP.run x = Ly.rootIdx r x)
    (hpos : ∀ x, Ly.rootPos x < (Ly.discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x ((Ly.discKeys x)[Ly.rootPos x]'(hpos x)) z) :
    SupportFoldProgram (InputBits D) 𝐝 r φ (plusFoldArity X S) target :=
  (𝐏).supportFold (plusLayoutFacts X S Ly words φ labMap dirMap clsSet discSet query idxP rootIdxP SgC SgD hmal hfam hr
    hidx hcong hread hNC hRC hND hRD hclsLen hdiscLen hroot hpos hsupp) hmal

/-- **Lemma 14.36 (Support) at the table of `D⁺`, from the fold over the discs at the layout**: a polynomial-time
program computing, at every input whose run ends with a closed record, and every closing of its expansion, a witness
set of the support of the table `F`. -/
theorem plusTable_14_36_of_layout [NeZero r] (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hr : 0 < r)
    (hidx : ∀ x, idxP.run x = (Ly.labKeys x).map fun k => 2 * Ly.labCode k)
    (hcong : ∀ x, ∀ k ∈ Ly.labKeys x, LabelCongruence φ (plusFoldDom X S words x) (labMap x (Ly.labCode k)))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x i a)
    (hNC : ∀ x, NeedC x ((𝐏).segLab x).length (𝐑 x))
    (hRC : ∀ x, ∀ k < ((𝐏).segCls x).length, 𝐑 x (((𝐏).segLab x).length + k) = SgC.rel x k)
    (hND : ∀ x, NeedD x (((𝐏).segLab x).length + ((𝐏).segCls x).length) (𝐑 x))
    (hRD : ∀ x, ∀ k < ((𝐏).segDisc x).length,
      𝐑 x (((𝐏).segLab x).length + ((𝐏).segCls x).length + k) = SgD.rel x k)
    (hclsLen : ∀ x, ((𝐏).segCls x).length = (Ly.clsKeys x).length)
    (hdiscLen : ∀ x, ((𝐏).segDisc x).length = (Ly.discKeys x).length * (Ly.nDir + 1))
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
    (plusLayoutFold X S Ly words φ labMap dirMap clsSet discSet query idxP rootIdxP SgC SgD hmal hfam hr hidx hcong
      hread hNC hRC hND hRD hclsLen hdiscLen hroot hpos hsupp)

end Facts

end SymPlGH.Paper.Section14Record
