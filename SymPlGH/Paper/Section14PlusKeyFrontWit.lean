module

public import SymPlGH.Paper.Section14PlusWrapFrontWit
public import SymPlGH.Paper.Section14PlusKeyFrontNames

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The untyped datum. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The turn coordinates of the flattened term of the disc of the root. -/
local notation "𝐖𝐜𝐑" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐑)
/-- The map of letters of `D⁺` to the flattened term of the disc of the root. -/
local notation "𝐥𝐦" => Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
  (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X)) (extMapAll rotateM closeM detachedM) (𝐜𝐑)
/-- The discs of the family. -/
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 16000000 in
/-- A single mapped letter of a cup supplies a right-end witness, including
when the wrap has a nonempty port. -/
theorem plusWrapCrossFront_wit {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    (Z : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (a : ℕ × ℕ)
    {port Xs : Word} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝔻} {p : List Step}
    (hkey : (Disc.wrap port Xs chi da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ)
    (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {up vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature up vd} {pd : List ℕ}
    (hb : CExpr.expandVars (𝐗) (𝐰) (flatten (𝐂) r.program (da.term (plusKinds (𝐂) r.program))) =
      some (⟨up, vd, ed⟩, pd))
    {i : ℕ} (hi : i < Xs.length)
    (htlW : (𝐥𝐦) a = (compressedBase (𝐜𝐑) p 0 + leafCount ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)) + 2 * i, 0) ∧
      ∃ w bb, (a.1, CExpr.cup (w, bb)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (𝐰) (w, bb))[a.2]? = some Xs[i]) :
    ∃ (w : ℕ) (b : Bool) (j : ℕ) (mD : ℕ) (hmD : mD < (𝐖𝐜𝐑).length),
      (a.1, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
      j < ((𝐰).word w).length ∧ blockLetter (𝐰) w ⟨a.1, 0, 0, b⟩ j = a ∧
      (portWordAt (𝐰) (w, b))[a.2]? = some Xs[i] ∧ (𝐂).isColour Xs[i] = false ∧
      ((𝐥𝐦) a, mD) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐑) 0 0 ∧
      (∀ z : tD.toOn.Tuple,
        (plusKeyFrontVars X r tD.E (plusRunLeaf X) tD.Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0 ∈
          𝐖𝐜𝐑 ∧
        plusHidOn X r tD.toOn z
            ((plusKeyFrontVars X r tD.E (plusRunLeaf X) tD.Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) =
          plusHidOn X r tD.toOn z ((𝐖𝐜𝐑)[mD])) ∧
      (a, (plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) a).getD 0) ∈
        𝐓𝐬 ∧
      PlusTurnWitOnN X t tD Z (𝐥𝐦) ((𝐖𝐜𝐑)[mD])
        ((plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) a).getD 0) := by
  obtain ⟨hlm, w, b, hleaf, hw, hword⟩ := htlW
  obtain ⟨dimE, hP, hv, hfront, hden, hpp, hone, hlink⟩ := plusDiscText_root_facts X H h tD hΔ
  obtain ⟨mD, hmD, hturn, hnames⟩ := plusWrapCross_rightNames_on X (t := tD.toOn) hP (plusRunLeaf X) hv hfront hden hpp
    hone hlink hkey hold hb hi
  have hxs : Xs[i] ∈ (𝐂).letters := by
    have hdk := (Section14Composite.Disc.family_sub (plusKinds (𝐂) r.program) tD.Δ hv _
      (mem_family_of_mem_discPruned (plusRunLeaf X) tD.Δ _ hkey)).1
    have hpd := partsDen_at_sub hden hdk
    have hpl : (𝐂).Listed (Xs ++ WordNode.dualWord Xs) :=
      (hpd.1 ((plusKinds (𝐂) r.program).cup Xs) (by simp [Disc.term, Term.parts])).2.2
    exact hpl _ (List.mem_append_left _ (List.getElem_mem hi))
  have hcol : (𝐂).isColour Xs[i] = false :=
    plusCatalogue_isColour_old X _ _ (hold _ (List.getElem_mem hi)) _
  have hlt : a.2 < (portWordAt (𝐰) (w, b)).length := (List.getElem?_eq_some_iff.mp hword).1
  obtain ⟨hjl, hbl, -⟩ := p36_wrapPort_letter (𝐰) (q := (w, b)) rfl a.1
    a.2 hlt
  obtain ⟨hlab, hrch⟩ := c1TurnCup_lab_reach X H.concrete h hleaf hw hword hcol
  obtain ⟨mT, hmT⟩ := Option.isSome_iff_exists.mp (plusTurnIdxAt_of_mem (X := X) (R := routeTyping X)
    (ex := concExtra X) (ws := 𝐰) (c := 𝐜𝐭) (mem_hidCarriers_cup hleaf hlt))
  obtain ⟨hcarT, hmTl, -⟩ := plusTurnIdxAt_spec t.hE hmT
  refine ⟨w, b, _, mD, hmD, hleaf, hw, hjl, hbl, hword, hcol, hlm ▸ hturn, hnames, ?_⟩
  rw [hmT, Option.getD_some]
  exact ⟨hcarT, mD, hmD, rfl, _, hlab, hmTl, hcarT, hlm ▸ hturn, fun zT _ => hrch _⟩

end SymPlGH.Paper.Section14Record
