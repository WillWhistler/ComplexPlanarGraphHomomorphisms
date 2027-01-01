module

public import SymPlGH.Paper.Section14PlusTableInstance
public import SymPlGH.Paper.Section14PlusFoldLabelsQuery
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKeys
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsLeaf
public import SymPlGH.Paper.Section14PlusOneTable
public import SymPlGH.Paper.Section14PlusDiscWrapChoice
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# The query of the labels of the fold at `D⁺` (Lemma 14.36)

The labels of the fold of Lemma 14.36 at the table of `D⁺` are read at a tuple by one program (the field `read` of the
facts of the fold): at the even labels `2 ℓ` the map of the key at the place `ℓ` of the catalogue (`plusLabQ`, from the
kinds of the variables, the code of the data of Lemma 14.47, the lists of the leaves, the multiplications of an
occurrence, the pairs of the bands, the validity of the word keys and the closed texts, all as programs on the input),
at the odd labels `2 t + 1` the code of the entry `t` of the discs computed by a table from the codes of its row.

* `plusValidP`, `plusValidP_run`: **whether a word key names a value**, as a program;
* `plusFoldText_isSome`, `plusHasTextP`, `plusHasTextP_run`: an input has a closed text exactly when its run has an
  outcome, as a program;
* `plusKDP`, `plusKDP_run`: the kinds at the lifts of the variables of the text;
* `plusLabQP`, `plusLabQP_read`: **the query of the maps of the catalogue reads them on the domain of the fold**;
* `plusDirCodes`, `plusQuery_read`: **the query of the labels of the fold at `D⁺`**, the maps of the catalogue at the
  even labels and the codes of the discs at the odd labels;
* `wrapChoiceKeyP`, `plusWrapKeysP`: the keys of the choices of the wraps, as programs; `plusCatP_app_getElem`: the
  keys appended to the catalogue at their places; `plusFoldLy_choice`: **the members of a label key of the catalogue
  are the fibres of a choice equal to its map** (the fact `hchoice` at an entry whose choice is read at a key of the
  catalogue, a wrap entry at the key of its choice).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run appP appP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod

/-! ## The programs of the facts of the records -/

section Programs

/-- **Whether a word key names a value** at the record of the outcome, as a program: a band below the number of the
composites, an occurrence on the ribbon of its node, a slot with its child, a labelled leaf of the program, the unit. -/
def plusValidP : Program (Input D × PlusWordKey) Bool (prodBitEncoding (InputBits D) (wordKeyB)) BB :=
  let xP : Program (Input D × PlusWordKey) (Input D) (prodBitEncoding (InputBits D) (wordKeyB)) (InputBits D) :=
    projectFirst _ _
  let wP : Program (Input D × PlusWordKey) PlusWordKey (prodBitEncoding (InputBits D) (wordKeyB)) (wordKeyB) :=
    projectSecond _ _
  let tP : Program (Input D × PlusWordKey) ℕ _ NB := (projectFirst _ _).comp wP
  let aP : Program (Input D × PlusWordKey) ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp wP)
  let sP : Program (Input D × PlusWordKey) (List (ℕ × ℕ)) _ (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP))
  let bP : Program (Input D × PlusWordKey) ℕ _ NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP)))
  let cP : Program (Input D × PlusWordKey) ℕ _ NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP)))
  ifProgram (isNatProgram tP 0) ((plusBandKeyValP X S).comp (xP.fanout aP))
    (ifProgram (isNatProgram tP 1) ((plusOccValP X S).comp (xP.fanout (aP.fanout (sP.fanout bP))))
      (ifProgram (isNatProgram tP 2) ((plusSlotValP X S).comp (xP.fanout (aP.fanout (bP.fanout cP))))
        (ifProgram (isNatProgram tP 3) ((plusLeafKeyP X S).comp (xP.fanout aP)) (isNatProgram tP 4))))

/-- **At every outcome the program decides whether a word key names a value.** -/
theorem plusValidP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (w : PlusWordKey) : (plusValidP X S).run (x, w) = (plusWordF X Cp r w).isSome := by
  obtain ⟨t, a, s, b, c⟩ := w
  have hleaf : (plusLeafKeyP X S).run (x, a) = decide (a < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes ∧
      (Record.ribbonDiagram 𝐂 𝐊 r).progNode a = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) a) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact plusLeafKeyP_run X S h a
  simp only [plusValidP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, plusBandKeyValP_run X S h, plusOccValP_run X S h, plusSlotValP_run X S h, hleaf]
  unfold plusWordF
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> by_cases h3 : t = 3 <;>
    by_cases h4 : t = 4 <;> simp only [h0, h1, h2, h3, h4, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true] <;> (try omega) <;> (try split_ifs) <;> simp_all

/-- **An input has a closed text exactly when its run has an outcome** (the text of the expansion of a closed record
of the run closes, Lemma 14.54 (ML1)). -/
theorem plusFoldText_isSome (x : Input D) : (plusFoldText X S x).isSome = ((S.pieces.run x).outcome).isSome := by
  rcases ho : (S.pieces.run x).outcome with _ | ⟨r, root⟩
  · unfold plusFoldText
    rw [ho]
    rfl
  · obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S ho
    rw [plusFoldText_eq X S ho hE]
    rfl

/-- **Whether an input has a closed text**, as a program: whether its run has an outcome. -/
def plusHasTextP : Program (Input D) Bool (InputBits D) BB :=
  (optionIsSome (prodBitEncoding recordData natBitEncoding)).comp (plusOutP X S)

theorem plusHasTextP_run (x : Input D) : (plusHasTextP X S).run x = (plusFoldText X S x).isSome := by
  rw [plusHasTextP, Program.comp_run, optionIsSome_run, plusOutP_run, plusFoldText_isSome]

/-- **The kinds at the lifts of the variables of the text of the expansion of the outcome**, as a program. -/
def plusKDP : Program (Input D) (List (Fin ((𝐓𝐃).letters + 1))) (InputBits D) (kindListBits (𝐓𝐃).letters) :=
  Classical.choose (Section14Concrete.exists_liftKindsP X S)

theorem plusKDP_run : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
    ∀ {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
      (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
        some (⟨[], [], E⟩, ps)),
      (plusKDP X S).run x = List.ofFn fun j : Fin ps.length =>
        ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1 E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex :=
  Classical.choose_spec (Section14Concrete.exists_liftKindsP X S)

end Programs

/-! ## The query of the maps of the catalogue -/

section LabQuery

variable (x₀ : 𝐒𝐥) (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (words : List GroupWordNode)

/-- **The query of the maps of the catalogue at `D⁺`**: `plusLabQ` at the programs of the outcome and the catalogue
`plusCatP`. -/
def plusLabQP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r') :=
  plusLabQ X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S) (plusValidP X S) hK
    (plusCatP X S x₀ restP) (plusHasTextP X S)

/-- **The query reads the maps of the catalogue on the domain of the fold** (Lemma 14.36). -/
theorem plusLabQP_read (x : Input D) (ℓ : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝)
    (hz : plusFoldDom X S words x z) :
    (plusLabQP X S x₀ restP hK).run ((x, ℓ), List.ofFn z) =
      plusLabMap X hK S words (fun x => (plusCatP X S x₀ restP).run x) x ℓ z :=
  plusLabQ_read X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S) (plusValidP X S)
    hK (plusCatP X S x₀ restP) (plusHasTextP X S) S words (fun x => (plusCatP X S x₀ restP).run x) (plusKDP_run X S)
    (fun _ _ _ h => plusRibbonCodeP_run X S h) (fun _ _ _ h y j => plusLeafValP_run X S h y j)
    (fun Dg Y s o => plusOccCodeP_run Dg Y s o) (fun _ _ _ h i k y => plusBandP_run X S h i k y)
    (fun _ _ _ h w => plusValidP_run X S h w) (fun _ => rfl) (plusHasTextP_run X S) x ℓ z hz

/-! ## The query of the labels of the fold -/

variable {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] [NeZero r'] (Sh : DiscShapes Kf Vf r')
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D) (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')

/-- **The codes of the discs at a tuple**: the code of the entry `t` computed by the table `out` from the codes of the
entries of its row at its choice (`codeList`). -/
def plusDirCodes (x : Input D) (t : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Fin r' :=
  (codeList Sh entsP chooseP out x (List.ofFn z)).getD t 0

/-- **The query of the labels of the fold at `D⁺`** (Lemma 14.36; the fact `hread` of `plusTable_14_36_at_plus`): one
program reads, on the domain of the fold, at the even labels `2 ℓ` the map of the key at the place `ℓ` of the
catalogue and at the odd labels `2 t + 1` the code of the entry `t` of the discs (`plusDirCodes`), for a table `out`
vanishing at the lists longer than a bound. -/
theorem plusQuery_read (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) :
    ∃ query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
        (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
        (finBitEncoding r'),
      ∀ x i a, plusFoldDom X S words x a →
        query.run ((x, i), List.ofFn a) =
          PlusFoldLayout.layoutLab r' (plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x)
            (plusDirCodes X S Sh entsP chooseP out) x i a := by
  obtain ⟨dirQ, hdirQ⟩ := exists_codeQueryP Sh entsP chooseP out H hout
  obtain ⟨P, hP⟩ := exists_layoutQueryP (plusLabQP X S x₀ restP hK) dirQ
  exact ⟨P, layoutQuery_read (plusFoldDom X S words)
    (plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x) (plusDirCodes X S Sh entsP chooseP out)
    (plusLabQP X S x₀ restP hK) dirQ P hP (fun x i a ha => plusLabQP_read X S x₀ restP hK words x i a ha)
    (fun x i a _ => hdirQ x i (List.ofFn a))⟩

end LabQuery

/-! ## The keys of the choices in the catalogue -/

section Keys

/-- The data of the key of the choice of a wrap: the occurrence, the reader variables of the gate and the atoms of the
two numbers. -/
abbrev WrapKeyData := (ℕ × List (ℕ × ℕ) × ℕ) × (List ℕ × LKey X)

/-- The encoding of the data of the key of the choice of a wrap. -/
abbrev wrapKeyDataB : BitEncoding (WrapKeyData X) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB))
    (prodBitEncoding (listBitEncoding NB) (lKeyB X))

variable (x₀ : 𝐒𝐥)

/-- The key of the local labels at the reader variables, as a program on a list of variables. -/
def localLabKeyP {I : Type} {eI : BitEncoding I} (jsP : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I (LKey X) eI (lKeyB X) :=
  mapWithProgram jsP ((constant _ (wKeyB) ((4, 0, [], 0, 0) : WKey)).fanout
    ((constant _ BB true).fanout ((entProgram NB).fanout (constant _ (finTypeBits 𝐒𝐥) x₀))))

theorem localLabKeyP_run {I : Type} {eI : BitEncoding I} (jsP : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (localLabKeyP X x₀ jsP).run i = localLabKey x₀ (jsP.run i) := by
  simp [localLabKeyP, localLabKey]

/-- **The key of the choice of a wrap**, as a program on its data. -/
def wrapChoiceKeyP : Program (WrapKeyData X) (LKey X) (wrapKeyDataB X) (lKeyB X) :=
  appP (appP (aoKeyOptP (finTypeBits 𝐒𝐥) (optionSome _ |>.comp (projectFirst _ _)))
      (localLabKeyP X x₀ ((projectFirst _ _).comp (projectSecond _ _))))
    ((projectSecond _ _).comp (projectSecond _ _))

theorem wrapChoiceKeyP_run (w : WrapKeyData X) :
    (wrapChoiceKeyP X x₀).run w = wrapChoiceKey x₀ w.1 w.2.1 w.2.2 := by
  simp only [wrapChoiceKeyP, appP_run, aoKeyOptP_run, Program.comp_run, optionSome_run, projectFirst_run,
    projectSecond_run, Option.map_some, Option.getD_some, localLabKeyP_run, wrapChoiceKey]

/-- **The keys of the choices of the wraps**, as a program, from a program of their data. -/
def plusWrapKeysP (dataP : Program (Input D) (List (WrapKeyData X)) (InputBits D) (listBitEncoding (wrapKeyDataB X))) :
    Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)) :=
  (mapFramedList (wrapChoiceKeyP X x₀)).comp dataP

theorem plusWrapKeysP_run
    (dataP : Program (Input D) (List (WrapKeyData X)) (InputBits D) (listBitEncoding (wrapKeyDataB X))) (x : Input D) :
    (plusWrapKeysP X x₀ dataP).run x = (dataP.run x).map fun w => wrapChoiceKey x₀ w.1 w.2.1 w.2.2 := by
  simp only [plusWrapKeysP, Program.comp_run, mapFramedList_run]
  exact List.map_congr_left fun w _ => wrapChoiceKeyP_run X x₀ w

/-- **The keys appended to the catalogue at their places**: after the names and the slots and the keys of `restP`,
the key number `k` of `extraP`. -/
theorem plusCatP_app_getElem
    (restP extraP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
    {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) {k : ℕ}
    (hk : k < (extraP.run x).length) :
    ∃ hi : 3 * (Record.ribbonDiagram 𝐂 𝐊 r).nNodes + (restP.run x).length + k <
        ((plusCatP X S x₀ (appP restP extraP)).run x).length,
      ((plusCatP X S x₀ (appP restP extraP)).run x)[3 * (Record.ribbonDiagram 𝐂 𝐊 r).nNodes +
        (restP.run x).length + k] = (extraP.run x)[k] := by
  have hl := length_plusCatNS X (Cp := Cp) x₀ r
  rw [plusCatP_run X S x₀ _ h, appP_run]
  refine ⟨by simp only [List.length_append, hl]; omega, ?_⟩
  rw [List.getElem_append_right (by simp only [hl]; omega), List.getElem_append_right (by simp only [hl]; omega)]
  congr 1
  simp only [hl]
  omega

variable (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} [NeZero r'] (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (words : List GroupWordNode)
  {Cp₀ : FramedCyclicPresentation D period} {finite : Cp₀.HasFiniteRawType}
  {hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X)}
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
  (DiscKey : Type) (discKeys : Input D → List DiscKey) (nDir : ℕ) (rootPos : Input D → ℕ)

/-- **The members of a label key of the catalogue are the fibres of a choice equal to its map** (the fact `hchoice`
at an entry whose choice is read at the key at the place `i` of the catalogue): the member at the index `labIdx i v`
of the layout `plusFoldLy` is the set of the tuples of the domain at which the choice is `v`. -/
theorem plusFoldLy_choice
    {clsSet : (x : Input D) → (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀
      restP DiscKey discKeys nDir rootPos).ClsKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    {discSet : (x : Input D) → DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    {dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r'}
    (x : Input D) {i : ℕ} (hi : i < ((plusCatP X S x₀ restP).run x).length)
    (choice : (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
    (hch : ∀ z, plusFoldDom X S words x z →
      choice z = plusLabMap X hK S words (fun x => (plusCatP X S x₀ restP).run x) x i z)
    (v : Fin r') (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP DiscKey discKeys nDir
        rootPos).layoutRel r' (plusFoldDom X S words)
        (plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x) clsSet discSet dirMap x
        ((plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP DiscKey discKeys
          nDir rootPos).labIdx r' x i v) z ↔
      plusFoldDom X S words x z ∧ choice z = v :=
  layoutRel_choice_of_labKey _ (NeZero.pos r') x (by simpa only [plusFoldLy, List.length_range] using hi) choice
    (fun z hz => by simpa only [plusFoldLy, List.getElem_range] using hch z hz) v z

end Keys

end SymPlGH.Paper.Section14Record
