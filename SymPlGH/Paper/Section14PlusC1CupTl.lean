module

public import SymPlGH.Paper.Section14PlusC1CupRoot
public import SymPlGH.Paper.Section14PlusC1CupLeafAtom
public import SymPlGH.Paper.Section14PlusC1CupLookL
public import SymPlGH.Paper.Section14PlusC1CupDataOutcome
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyPlane
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnOn

/-!
# The letter of `T` at a cup leaf of a local tensor, as a program (Lemma 14.36)

The program `cupTlP` folds the rows of the nodes at the leaf zero (`cupFoldP`, capped), takes the keys of the disc of
the root and reads the letter at the position and the leaf (`cupLookP`); where the data programs are right and the
states fit the cap, it computes `cupLook` of the rows of the root (`cupTlP_run`). At the outcome of the run, with the
data programs of `cupData_outcome` and the cap of `cupFold_fits`, the letter it prints at a cup leaf of a local tensor
of the family of the disc with the seams of the root is taken by the letter map of `D⁺` to the leaf, and is a letter
of a cup of `T` of a node of the program with the letter of the cup leaf there (`c1Tl_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)

/-- **The letter of `T` at a leaf of a local tensor, as a program**: the keys of the root from the capped fold of the
rows, read at the position and the leaf. -/
def cupTlP (C e : ℕ) : Program (I × (List Step × ℕ)) (ℕ × ℕ) (prodBitEncoding eI (prodBitEncoding stepsBits NB))
    (prodBitEncoding NB NB) :=
  cupLookP.comp (((projectFirst geomKeysBits geomKeysBits).comp
    (getDP (rRoot.comp (recP.comp (projectFirst _ _)))
      ((cupFoldP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP C e).comp
        ((keyElemsP recP).comp (projectFirst _ _))) ([], []))).fanout (projectSecond _ _))

theorem keyMark_root (r : Record) : keyMark r r.rootNode = true := by
  simp only [keyMark, decide_eq_true_eq]
  exact root_mem_marks _ _ _

/-- **Where the data programs are right and the states fit the cap, the program computes the lookup of the rows of
the root.** -/
theorem cupTlP_run (x : I) (p : List Step) (jloc : ℕ) (C e : ℕ) (hinv : RunInv K (recP.run x))
    (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcupW : ∀ (i p : ℕ), ((recP.run x).exprs[i]? = some (ENode.cup p) ∨
      ∃ a n, (recP.run x).exprs[i]? = some (ENode.placeCup p a n)) → p < (recP.run x).program.length)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP j x
        ((recP.run x).exprs.getD j (.cup 0)))
    (hroot : (recP.run x).rootNode < (recP.run x).exprs.length)
    (hw : WrapNodeAt Cat K (recP.run x) (recP.run x).rootNode 0)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
        cupLenP closeP x (keyMark (recP.run x)) k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e) :
    (cupTlP recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP C e).run
        (x, (p, jloc)) =
      cupLook (Record.cupRows Cat K (recP.run x) leg cands (recP.run x).rootNode 0).1 p jloc := by
  simp only [cupTlP, Program.comp_run, Program.fanout_run, getDP_run, projectFirst_run, projectSecond_run, rRoot_run,
    keyElemsP_run]
  rw [cupFoldP_run recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x _ C e hbound,
    cupState_get recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x _ _ le_rfl _
      hroot,
    cupState_used Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP
      x hinv hshape hcupW hdata _ hroot (keyMark_root _) ⟨0, hw⟩]
  exact cupLookP_rows Cat K (recP.run x) leg cands hshape.noBend _ p jloc

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X

set_option maxHeartbeats 1600000 in
/-- **The letter of `T` at a cup leaf of a local tensor of the family of the root with the seams, as a program on the
inputs** (Lemma 14.36): at every outcome of the run, for a local tensor `Λ'` at the position `p` of the family of the
disc with the seams of the root and a cup leaf at the leaf `jloc` of the written-out `Λ'` on a listed letter `a` off
the colour wires, the letter printed at `(p, jloc)` is taken by the letter map of `D⁺` to the leaf `jloc` of `Λ'` in
the written-out disc of the root, and it is a letter of a cup of `T` at a node of the program, with the letter `a`
there. -/
theorem c1Tl_exists (hmc : H.concrete.pieces.MapCosts) :
    ∃ tlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
        (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB),
      ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
        (tD : PlusDiscText X Cp r) (_hΔ : tD.IsRoot' 𝐬𝐜 root)
        (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
        {tix : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
        {b : Body Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {p : List Step}
        (_hfamt : tD.Δ.family[tix]? = some (Disc.local u (some l) b, p))
        {jloc : ℕ} {a : Letter}
        (_hleaf : (jloc, CExpr.cup (𝐂.leafAddr r.program a, false)) ∈ leavesFrom (flatten 𝐂 r.program l) 0)
        (_ha : a ∈ 𝐂.letters) (_hc : 𝐂.isColour a = false),
        Record.letterMapD' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 (Record.c1Ext 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜)
            (extMapAll rotateM closeM detachedM) (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ))
            (tlP.run (x, (p, jloc))) =
          (compressedBase (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ)) (p ++ [.compL]) 0 +
            jloc, 0) ∧
        ∃ w bb, ((tlP.run (x, (p, jloc))).1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧
          w < 𝐂.n0 r.program ∧ (portWordAt (runWs X Cp r) (w, bb))[(tlP.run (x, (p, jloc))).2]? = some a := by
  obtain ⟨tp, hdata⟩ := cupData_outcome X H.concrete hmc
  obtain ⟨Cc, ec, hfit⟩ := cupFold_fits
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (portLeafP (discLensP X H.concrete) (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete) tp))
    (placePortP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (cupLenP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete)) (plusRecP X H.concrete)
  refine ⟨cupTlP (plusRecP X H.concrete)
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (portLeafP (discLensP X H.concrete) (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete) tp))
    (placePortP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (cupLenP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete)) Cc ec, ?_⟩
  intro x r root h tD hΔ rotateM closeM detachedM tix u l b p hfamt jloc a hleaf ha hc
  obtain ⟨hcl, -, -, -, hinv, -, -, hroot, hlt, -⟩ := H.concrete.pieces.outcome_spec h
  have hn := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hd := hdata x r root h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hcw := c1_cupWords H h
  have hw := c1_wrapNode_root H h
  -- the cup atom of the leaf
  obtain ⟨hvalid, -, hshA⟩ := c1HidTurns_root_facts X H h tD hΔ
  have hf : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hfamt
  obtain ⟨hsub, hv⟩ := Disc.family_sub _ _ hvalid _ hf
  have hin : InPort (plusKinds 𝐂 r.program) l := hv.2.1
  have hshl : Section14Composite.AtomShapes 𝐂 r.program l := by
    rw [atomShapes_iff] at hshA ⊢
    exact ⟨fun a hm => hshA.1 a (Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, hm])),
      fun w hw => hshA.2 w (Term.sub_idents _ _ _ hsub w (by simp [Disc.term, Term.idents, hw]))⟩
  obtain ⟨Xw, o', j, hX, hj, hjl⟩ := cupAtom_of_leaf (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    hin hshl hleaf ha hc
  have hΔ' : (Record.partsAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r r.rootNode).disc = some tD.Δ := by
    rw [hroot]; exact hΔ
  obtain ⟨hlm, p', hp', hleafT, hword⟩ := cupLook_spec_outcomeL H h rotateM closeM detachedM hΔ' hf hX hj hjl
  have hr := plusRecP_run X H.concrete h
  subst hr
  rw [cupTlP_run 𝐂 𝐊 (Record.discLeg 𝐂 𝐊 ((plusRecP X H.concrete).run x)) 𝐬𝐜 (plusRecP X H.concrete) _ _ _ _ _ _ _ _
    _ _ x p jloc Cc ec hinv hsh hcw hd hlt hw (hfit 𝐊 x hinv hn)]
  exact ⟨hlm, _, false, hleafT, 𝐂.flatAddr_lt _ p' hp', hword⟩

end SymPlGH.Paper.Section14Record
