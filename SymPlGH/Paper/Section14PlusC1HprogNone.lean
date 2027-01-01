module

public import SymPlGH.Paper.Section14PlusC1ExQFin
public import SymPlGH.Paper.Section14PlusC1HidQ1
public import SymPlGH.Paper.Section14PlusC1HnmNumEntry
public import SymPlGH.Paper.Section14PlusKindProgs
public import SymPlGH.Paper.Section14PlusDiscTotalRunFull
public import SymPlGH.Paper.Section14PlusDiscVarRunFinal

/-! # Rule 1 without a local tensor. Only the cap letters of the legs need a name. -/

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

attribute [local instance] Classical.propDecidable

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
  (capLegP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB))

/-- The key program of the entries of Rule 1. -/
local notation "𝐊𝐅" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD capLegP (c1HidQ1P X H)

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
/-- The entry at `t` with its index and the input: the input of the programs of the entry. -/
local notation "𝐲" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐉)
/-- The entries of the hidden turns and of the legs printed at the entry. -/
local notation "𝐐" x:max t:max ht:max => (c1KeyQ1P' X H legPosP capLegP (c1HidQ1P X H)).run (𝐲 x t ht)
/-- The pair indices printed at the entry. -/
local notation "𝐓𝐈" x:max t:max ht:max => (c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht)
/-- The place of the first code at a start in the name component of a key. -/
local notation "𝐏𝟏" ti:max js:max => (List.length (List.filter (fun i => i % 2 == 0) ti)) +
  (List.length (List.filter (fun i => i % 2 == 1) ti)) + List.length js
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
    (plusSeamCands X)) (extMapAll ext ext ext) (𝐜𝐃 tD)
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
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) 𝐜𝐮 plusTabTurns
  (runText X Cp r) 0 0

local notation "𝐄𝐦" => (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
local notation "𝐉𝐬" x:max t:max ht:max => (c1EntJsTP X H jsD kD).run (𝐲 x t ht)
local notation "𝐞𝐏" s₀:max => c1ExFinQP X H legPosP lamC csP posP kD fP jsD capLegP (c1HidQ1P X H) s₀ Kp M

set_option maxHeartbeats 2500000 in
private theorem noneAtomCount (u : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) :
    (c1Q1Atoms X u).length = u.length * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) := by
  induction u with
  | nil => simp [c1Q1Atoms]
  | cons e u ih =>
    simp only [c1Q1Atoms, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    simp only [aoKey, c1LeafKey, List.length_map, List.length_cons]
    ring

set_option maxHeartbeats 4000000 in
/-- The key of an entry without a local tensor occurs at tag zero. -/
theorem c1KeyFin_nk_none {x : Input D}
    (hep : ∀ x, ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b) :
    ((plusNkP X ep (plusIsAP X) 𝐊𝐅).run x).getD t ([], []) = 𝐊𝐅.run (𝐲 x t ht) := by
  rw [plusNkP_run, hep, List.getD_eq_getElem _ _ (by simpa using ht)]
  simp only [List.getElem_mapIdx, List.getElem_map]
  have hA : (plusIsAP X).run (𝐲 x t ht) = true := by
    simp only [plusIsAP_run, plusRunEntry', plusC3TagP_run, discEntryOf, hδ, discTag]
    exact decide_eq_true (Nat.zero_le 1)
  simp only [hA, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- Without a local tensor the first leg is at offset zero. Both label counts fit the common bounds. -/
theorem c1ExFinQP_none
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
    (hMB : c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X)) ≤ M)
    (hKB : (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) ≤ Kp)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (s₀ : (𝐓𝐃).sorts) :
    𝐐 x t ht = (c1LegPosE (𝐚 r b) [[]]).map (fun m => (c1Q1DescP X H.concrete).run
      (x, capLegP.run (𝐲 x t ht, m))) ∧
    (c1Q1Atoms X (𝐐 x t ht)).length ≤ Kp ∧
    (𝐊𝐅.run (𝐲 x t ht)).2.length ≤ M ∧
    c1LegExQ_val X ((𝐞𝐏 s₀).run (𝐲 x t ht)) =
      (c1LegKs X H.concrete (fun m => capLegP.run (𝐲 x t ht, m)) tT s₀ x 0
          (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1) (c1LegPosE (𝐚 r b) [[]]),
        (c1Q1Atoms X (𝐐 x t ht)).length, (𝐊𝐅.run (𝐲 x t ht)).2.length,
        𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐬 x t ht)) := by
  have hE := c1KeyFinal_entry' X H legPosP lamC csP posP kD fP jsD capLegP (c1HidQ1P X H) hlp hjs
    (Classical.choose_spec (c1LocalArity_bnd X H)) (c1HidQ1P_length X H) hMB
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    s₁ (fun _ _ _ h => plusDiscText_starts H h) h hT ht hδ
  obtain ⟨hk, -, hq, hlen, hjsl, -⟩ := hE
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.nil_append] at hq
  have hA : (c1Q1Atoms X (𝐐 x t ht)).length ≤ Kp := by
    rw [noneAtomCount, hq, List.length_map]
    exact le_trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.le_add_left _ _))) hKB
  have hN : (𝐊𝐅.run (𝐲 x t ht)).2.length ≤ M := by
    rw [hk, c1KeyT_snd_length, List.length_map]
    exact hjsl
  refine ⟨hq, hA, hN, ?_⟩
  have he := c1ExFinQP_run X H legPosP lamC csP posP kD fP jsD capLegP (c1HidQ1P X H) s₀ Kp M
    (𝐲 x t ht) h tT (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1) (c1LegPosE (𝐚 r b) [[]])
    (hlp x r root h t ht p none b hδ)
    (legFvRootP_run_legs X H _ _ s₁ (fun _ _ _ h => plusDiscText_starts H h) h hT ht hδ)
    hlen hA hN
  rw [he, c1Q1BaseP_none X H (c1HidQ1P X H) ht hδ]
  rfl

set_option maxHeartbeats 12000000 in
/-- The three conclusions used by Rule 1 in the absence of a local tensor. We use the length
of the actual variable list in the key. The same list is printed by the decoder. -/
theorem plusC1_hprog_none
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
    (hMB : c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X)) ≤ M)
    (hKB : (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) ≤ Kp)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words).starts) →
      Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words).code s)))
    (s₀ : (𝐓𝐃).sorts)
    (ext : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hlegs : ∀ tD : PlusDiscText X Cp r, tD.Δ = plusSeamRootDisc X (Cp := Cp) r → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
      (∃ (w : ℕ) (bb : Bool) (a : Letter),
        ((capLegP.run (𝐲 x t ht, m)).1, CExpr.cap (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧ w < (concreteCat X).n0 r.program ∧
        (portWordAt (runWs X Cp r) (w, bb))[(capLegP.run (𝐲 x t ht, m)).2]? = some a ∧ (concreteCat X).isColour a = false) ∧
      (c1TiP X H.concrete).run (x, (capLegP.run (𝐲 x t ht, m))) < (𝐰𝐜).length ∧ ((capLegP.run (𝐲 x t ht, m)), (c1TiP X H.concrete).run (x, (capLegP.run (𝐲 x t ht, m)))) ∈ 𝐓𝐬 ∧
      PlusTurnWitOnN X tT tD
        (fun zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
        (𝐥𝐦 tD) ((𝐟𝐯 r tD (𝐋𝐭 x t ht).2.1).getD m 0) ((c1TiP X H.concrete).run (x, (capLegP.run (𝐲 x t ht, m))))) :
    ∃ numOf : Fin r' → ℕ → ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a),
      (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
        plusSeamFrZ X (Cp := Cp) r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m = numOf (𝐋𝐌 x (𝐤𝐭 x t) z) m) ∧
      c1ItemsFQ X r₁ r₂ s₀ (𝐚 r b, [[]]) ((𝐞𝐏 s₀).run (𝐲 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
        (fun l => c1ItemsE (M := plusML X (routeTyping X) (concExtra X)) (S := 𝐄𝐦) (𝐓𝐋𝐔)
          (𝐚 r b) [[]] (numOf l)) ∧
      c1TailFQ X r₁ r₂ s₀ (𝐚 r b, [[]]) ((𝐞𝐏 s₀).run (𝐲 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
        (fun l => c1TailE (R := 𝐓𝐃) (S := 𝐄𝐦) (𝐚 r b) [[]] (numOf l)) := by
  obtain ⟨hq1, hKl, hMl, he⟩ :=
    c1ExFinQP_none X H legPosP lamC csP posP kD fP jsD capLegP s₁ hlp hjs hMB hKB h ht hδ tT hT s₀
  have hkey := c1KeyFin_nk_none X H ep legPosP lamC csP posP kD fP jsD capLegP hep ht hδ
  have hk : 𝐊𝐅.run (𝐲 x t ht) = c1KeyT X (c1Q1Atoms X (𝐐 x t ht)) (𝐓𝐈 x t ht)
      (𝐉𝐬 x t ht ++ (𝐐 x t ht).map Prod.snd) := by
    rw [c1KeyFinP'_run, c1NamesP'_run]
  refine ⟨c1NumOfQ X r₁ r₂ (c1Q1Atoms X (𝐐 x t ht)).length (𝐊𝐅.run (𝐲 x t ht)).2.length
      (𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐬 x t ht)) (c1LegPosE (𝐚 r b) [[]])
      (c1LegKs X H.concrete (fun m => capLegP.run (𝐲 x t ht, m)) tT s₀ x 0
        (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1) (c1LegPosE (𝐚 r b) [[]])) s₀,
    ?_, c1ItemsFQ_eqK X r₁ r₂ s₀ (𝐚 r b, [[]]) _ he (𝐋𝐭 x t ht).2.2.1,
    c1TailFQ_eqK X r₁ r₂ s₀ (𝐚 r b, [[]]) _ he (𝐋𝐭 x t ht).2.2.1⟩
  intro z hz m hm
  refine plusC1_hnum_entry X H ep (plusIsAP X) 𝐊𝐅 words x₀ hK hKp hM h12 s₁ h ht tT hT _ hkey hMl _ ?_ z hz m hm
  intro tD hroot hone zT hzT m hm
  obtain ⟨tD0, hroot0, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  have eE : (𝐭𝐃 x r tT).E = tD.E := by
    rw [hrd, ← plusDiscText_root_eq X hroot0 hroot]
    rfl
  have hdΔ : plusRunDisc' X H.concrete (plusSeamCands X) x = tD.Δ :=
    Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hroot)
  have hfv : 𝐟𝐯 r tD (𝐋𝐭 x t ht).2.1 = 𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1 := by rw [eE]
  have hΔ : tD.Δ = plusSeamRootDisc X (Cp := Cp) r := by
    rw [plusSeamRootDisc_eq X H h]
    exact hdΔ.symm
  have hleg := hlegs tD hΔ
  rw [hfv] at hleg
  rw [hfv, hk]
  exact c1NumOfQ_desc X H.concrete h tT tD (𝐁𝐫 r root tT tD) words dflt hone (𝐥𝐦 tD)
    (fun zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT) (fun _ h => h)
    (letterStepSimOnS_witOn_full X H h tT tD hroot s₁ (fun _ => True) ext ext ext words _
      (fun _ h => h))
    (hvar_letterMap_run_final X H h tT tD hroot _ (fun _ => True) ext ext ext)
    (fun zT hz => plusRunBridge'_fill_hcodes (plusSeamCands X) _ _ root tT tD s₁ (fun _ => True)
      (hpair x r tT hT root h tD hroot hone) (hβ x r tT hT root h tD hroot hone) words hz)
    (c1LegTurnF X H.concrete (fun m => capLegP.run (𝐲 x t ht, m)) x (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1)
      (c1LegPosE (𝐚 r b) [[]])) hKp hM h12 (𝐐 x t ht) (𝐓𝐈 x t ht) (𝐉𝐬 x t ht) hKl
    (by rw [← hk]; exact hMl) (plusHidR X x₀) (𝐟𝐯 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht).2.1) (c1LegPosE (𝐚 r b) [[]]) _ s₀
    (c1Leg_hQ X H.concrete (fun m => capLegP.run (𝐲 x t ht, m)) h tT tD _ (𝐥𝐦 tD) _ _ [] (𝐐 x t ht) hq1 s₀ hleg)
    hzT hm


end SymPlGH.Paper.Section14Record
