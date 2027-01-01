module

public import SymPlGH.Paper.Section14PlusC1HprogNames
public import SymPlGH.Paper.Section14PlusC1CapLeg

/-!
# The codes, the names at the listed turns and the numbers of the front of an entry of Rule 1 (Lemma 14.36, Lemma 14.50)

At the key program of the entries of Rule 1 with the entries of the hidden turns `c1HidQ1P` and the letters of the legs
printed by the program `c1CapLegP₀` of the letters of `T` carrying the legs: at an input with an outcome whose text
closes, at an entry `.local p (some l) b` of the list at the root with seams, the codes of the variables of the local
tensor, the names at the turns of the window of the local tensor off the colour turns and the numbers of the front at the
legs are read off the label of the key (`plusC1_hprog_final`): the clauses of the codes, of the names and of the
numbers of the premise `hprog` of `plusC1D_entry_some`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB TB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

attribute [local irreducible] routeKeyData c1TiP

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))

/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))

/-- **The letters of `T` carrying the legs of the entries of Rule 1**, as a program on the entries and the positions of
the legs (`capLegP_exists`). -/
def c1CapLegP₀ : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB) :=
  Classical.choose (capLegP_exists X H)

/-- The key program of the entries of Rule 1. -/
local notation "𝐊𝐅" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) (c1HidQ1P X H)

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥) {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')
variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
variable (s₁ : Fin 𝐝)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep (plusIsAP X) 𝐊𝐅).run x)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The index of the label key of the entry at `t`. -/
local notation "𝐤𝐭" x:max t:max => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + t
/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- A tuple of the table of an input carried to the closed text of the data of the root. -/
local notation "𝐳𝐃" hT:max z:max => plusFoldTupleD X H.concrete rd hT z
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" r:max => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" r:max root:max => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
/-- The key with names of an entry from the variables of its local tensor. -/
local notation "𝐤𝐞𝐲" x:max r:max root:max tT:max p:max atoms:max ti:max rest:max =>
  c1KeyT X atoms ti ((entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length) ++ rest)


/-- The entry at `t` with its index and the input: the input of the programs of the entry. -/
local notation "𝐲" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐉)
/-- The entries of the hidden turns and of the legs printed at the entry. -/
local notation "𝐐" x:max t:max ht:max => (c1KeyQ1P' X H legPosP (c1CapLegP₀ X H) (c1HidQ1P X H)).run (𝐲 x t ht)
/-- The pair indices printed at the entry. -/
local notation "𝐓𝐈" x:max t:max ht:max => (c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht)
/-- The variables of `T` at the variables of the local tensor of the entry. -/
local notation "𝐉𝐒" x:max r:max root:max tT:max p:max =>
  (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length)
/-- The place of the first code at a start in the name component of a key. -/
local notation "𝐏𝟏" ti:max js:max => (List.length (List.filter (fun i => i % 2 == 0) ti)) +
  (List.length (List.filter (fun i => i % 2 == 1) ti)) + List.length js
/-- The flattened term of the closed text of the data of the root. -/
local notation "𝐜𝐫" x:max r:max => flatten (concreteCat X) (Record.program r)
  (Disc.term (plusKinds (concreteCat X) (Record.program r)) (plusRunDisc' X H.concrete (plusSeamCands X) x))
/-- The turn coordinates of the closed text of the data of the root. -/
local notation "𝐖𝐂" x:max r:max tT:max => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐫 x r)
/-- The colour turns of the closed text of the data of the root. -/
local notation "𝐂𝐐" x:max r:max tT:max => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r)
  (runWs X Cp r) (𝐜𝐫 x r)
/-- The letters of the expansion. -/
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The arrangement items of a body. -/
local notation "𝐚" r:max b:max => arrBodyItems (concreteCat X) (Record.program r) 𝐥𝐨 b
/-- The bridge read through the keys at a closed disc of the root. -/
local notation "𝐁𝐫" r:max root:max tT:max tD:max => plusRunBridge' (plusSeamCands X)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
  (fun _ => plusFillTuple (PlusDiscText.hE tD) (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
/-- The flattened term of a closed text of the disc. -/
local notation "𝐜𝐃" tD:max => flatten (concreteCat X) r.program ((PlusDiscText.Δ tD).term (plusKinds (concreteCat X) r.program))
/-- The letter map of `D⁺` at a closed text of the disc. -/
local notation "𝐥𝐦" tD:max => Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
  (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X)) (extMapAll c1ExtNone c1ExtNone c1ExtNone) (𝐜𝐃 tD)
/-- The coordinates of the front of the key of the entry at a closed text of the disc. -/
local notation "𝐟𝐯" r:max tD:max p:max => plusKeyFrontVars X r (tD).E (plusRunLeaf X)
  (plusSeamRootDisc X (Cp := Cp) r) p

/-- The lifted letters. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The turn coordinates of a closed text of the disc. -/
local notation "𝐰𝐜𝐃" tD:max => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃 tD)
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) 𝐜𝐮 plusTabTurns
  (runText X Cp r) 0 0

set_option maxHeartbeats 320000 in
/-- **The letters printed by `c1CapLegP₀` at the legs of an entry of Rule 1** are letters of caps of `T` at nodes of the
program off the colour carrying the turn indices printed by `c1TiP`, at which the coordinates of the legs are witnessed,
at every closed text of the disc with seams of the root (`capLegP_exists`). -/
theorem c1CapLegP₀_legs {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tT : PlusClosedText X Cp r) {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b) :
    ∀ tD : PlusDiscText X Cp r, tD.Δ = plusSeamRootDisc X (Cp := Cp) r → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
      (∃ (w : ℕ) (bb : Bool) (a : Letter),
        (((c1CapLegP₀ X H).run (𝐲 x t ht, m)).1, CExpr.cap (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧ w < (concreteCat X).n0 r.program ∧
        (portWordAt (runWs X Cp r) (w, bb))[((c1CapLegP₀ X H).run (𝐲 x t ht, m)).2]? = some a ∧ (concreteCat X).isColour a = false) ∧
      (c1TiP X H.concrete).run (x, ((c1CapLegP₀ X H).run (𝐲 x t ht, m))) < (𝐰𝐜).length ∧ (((c1CapLegP₀ X H).run (𝐲 x t ht, m)), (c1TiP X H.concrete).run (x, ((c1CapLegP₀ X H).run (𝐲 x t ht, m)))) ∈ 𝐓𝐬 ∧
      PlusTurnWitOnN X tT tD
        (fun zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
        (𝐥𝐦 tD) ((𝐟𝐯 r tD (𝐋𝐭 x t ht).2.1).getD m 0) ((c1TiP X H.concrete).run (x, ((c1CapLegP₀ X H).run (𝐲 x t ht, m)))) := by
  intro tD hΔ
  unfold c1CapLegP₀
  exact (Classical.choose_spec (capLegP_exists X H)) h tT tD hΔ
    (fun zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
    c1ExtNone c1ExtNone c1ExtNone ht hδ

set_option maxHeartbeats 2000000 in
/-- **The codes, the names at the listed turns and the numbers of the front of an entry of Rule 1 read off the label of
its key** (Lemma 14.50, the clauses of the codes, of the names and of the numbers in the premise `hprog` of
`plusC1D_entry_some`), at the key program `c1KeyFinP'` with the letters of the legs `c1CapLegP₀` and the entries of the
hidden turns `c1HidQ1P`: the codes `c1CodeF`, the names `c1NameF` at the turns of the window off the colour turns and the
numbers `c1NumOfQ` with the places and sorts `c1LegKs` of the entries of the legs. -/
theorem plusC1_hprog_final
    (hpair : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v v')
    (hβ : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = none →
          ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
            ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
              (textLabelCode 𝐓𝐃 1)).isSome)
    (hep : ∀ x, ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), ∀ (p : Word)
        (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))))
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems (concreteCat X) r.program
          (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (hD : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      kD.run x = (𝐤𝐃 r root).map keyTok)
    (hMB : c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X)) ≤ M)
    (hKB : (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) ≤ Kp)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words).starts) →
      Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words).code s)))
    (s₀ : (𝐓𝐃).sorts)
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht))
    {w : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    (eΛ₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature hex.choose.u w)
    (eb₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀)
 :
    (∀ z, plusFoldDom X H.concrete words x z → ∀ j : Fin (𝐭𝐃 x r tT).ps.length,
      hex.choose.o + 1 ≤ (𝐭𝐃 x r tT).ps.get j → (𝐭𝐃 x r tT).ps.get j < hex.choose.o + 1 + Expr.arity eΛ₀ →
      c1CodeF X r₁ r₂ (𝐊𝐅.run (𝐲 x t ht)).2.length (𝐓𝐈 x t ht).length
          (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1)
          (𝐋𝐌 x (𝐤𝐭 x t) z) j =
        plusCodes ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (𝐳𝐃 hT z) j) ∧
    (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1HidTurns (𝐖𝐂 x r tT) (𝐂𝐐 x r tT) hex.choose.o (Expr.arity eΛ₀),
      (fun l' m => c1NameF X r₁ r₂ (c1Q1Atoms X (𝐐 x t ht)).length (𝐊𝐅.run (𝐲 x t ht)).2.length
          (𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐒 x r root tT (𝐋𝐭 x t ht).2.1)) ((c1HidLJP X H).run (𝐲 x t ht))
          (((c1HidQ1P X H).run (𝐲 x t ht)).map fun e => c1StartSort X tT s₀ e.2) s₀ hex.choose.o l'
          ((𝐖𝐂 x r tT).getD m 0)) (𝐋𝐌 x (𝐤𝐭 x t) z) m =
        plusHidOn X r (𝐭𝐃 x r tT) (𝐳𝐃 hT z) ((𝐖𝐂 x r tT).getD m 0)) ∧
    (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
      plusSeamFrZ X (Cp := Cp) r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m =
        c1NumOfQ X r₁ r₂ (c1Q1Atoms X (𝐐 x t ht)).length (𝐊𝐅.run (𝐲 x t ht)).2.length
          (𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐒 x r root tT (𝐋𝐭 x t ht).2.1)) (c1LegPosE (𝐚 r b) [[]])
          (c1LegKs X H.concrete (fun m => (c1CapLegP₀ X H).run (𝐲 x t ht, m)) tT s₀ x ((c1HidQ1P X H).run (𝐲 x t ht)).length
            (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1) (c1LegPosE (𝐚 r b) [[]])) s₀ (𝐋𝐌 x (𝐤𝐭 x t) z) m) :=
  plusC1_hprog_codes X H ep legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) words x₀ hK hKp hM h12 s₁ hpair hβ hep hlp
    hjs hD hMB hKB h ht hδ tT hT dflt s₀
    (c1CapLegP₀_legs X H words h tT ht hδ)
    hex eΛ₀ eb₀ he₀

end SymPlGH.Paper.Section14Record
