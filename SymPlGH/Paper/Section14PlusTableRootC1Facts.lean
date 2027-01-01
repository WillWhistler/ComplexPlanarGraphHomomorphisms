module

public import SymPlGH.Paper.Section14PlusTableRootPending
public import SymPlGH.Paper.Section14PlusPresEntry
public import SymPlGH.Paper.Section14PlusQsMask
public import SymPlGH.Paper.Section14PlusC1ExFinQ
public import SymPlGH.Paper.Section14PlusC1HprogNone
public import SymPlGH.Paper.Section14PlusBankTop
public import SymPlGH.Paper.Section14PlusBankSeamTop
public import SymPlGH.Paper.Section14PlusDiscC1SeamCover

/-!
# The facts of the entries of Rule 1 at the key program with names (proof of Lemma 14.36)

At the key program `c1KeyFinP'` with the letters of the legs `c1CapLegP₀` and the entries of the hidden turns
`c1HidQ1P`, the decoder data `c1ExFinQP`, the items and the last leg `c1ItemsFQ`, `c1TailFQ`, and the bank program
`c1BankP` with the colour mask `c1EntryQsP` and the prescription program `c1PresEntryP`, the facts of the entries of
Rule 1 hold (`plusRootC1Facts_at`): the clauses of `PlusRootC1Facts`, from the codes and the names of
`plusC1_hprog_final`, the numbers, items and last legs of `plusC1_hprog_some` and `plusC1_hprog_none`, the listed turns
of `c1HidTurns_cover_closed`, and the clauses `hLm` and of the top labels of the bank.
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
local notation "𝐖𝐂" x:max r:max _tT:max => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐫 x r)
/-- The colour turns of the closed text of the data of the root. -/
local notation "𝐂𝐐" x:max r:max _tT:max => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r)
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

local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐄𝐦" => (plusRD X 𝐑 𝐞𝐱).withMirrors.signature
local notation "𝐋𝐌𝐚" u:max ρ:max e:max μ:max => (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌)
  (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ e μ 1 1)
local notation "𝐆" => (plusTDatum X 𝐑 𝐞𝐱).Perms
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)


/-- **The listed turns cover the hidden readers of a key of Rule 1 at a split of its disc**: `c1HidTurns_cover_closed`
at a split `comp eΛ₀ eb₀` of the expansion of the disc. -/
theorem c1HidTurns_cover_split {R : RouteTyping} {ex : List PlusKey} (Cat : PlusCatalogue (plusDataAt X R ex))
    (wsr : WordProgram) {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} (hid)
    {u v : List (Fin (plusRD X R ex).letters)} {e : Expr (plusRD X R ex).signature u v} {lab} {p : List Step}
    {W' : List (Fin (plusRD X R ex).letters)} {o : ℕ} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X R ex)).σ e lab 1 E (plusRootLab ws hE hid) p W' o ρ)
    {w : List (Fin (plusRD X R ex).letters)} (eΛ₀ : Expr (plusRD X R ex).signature u w)
    (eb₀ : Expr (plusRD X R ex).signature w v) (he : e = Expr.comp eΛ₀ eb₀) (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoords X R ex Cat wsr ws c (i + o)) :
    ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i → (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (plusCore X R ex)).kindAt 1 E (i + 1 + o) = .reader x) →
        ∃ m ∈ c1HidTurns (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)
          (plusColourCoords X R ex Cat wsr ws c) o (Expr.arity eΛ₀),
          (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c).getD m 0 = i + 1 + o := by
  subst he
  exact c1HidTurns_cover_closed Cat wsr hid hD Q hQ

attribute [local irreducible] c1BankP c1ExFinQP c1KeyFinP' c1PresEntryP c1EntryQsP plusRootRunOf
set_option maxHeartbeats 990000 in
/-- **The facts of the entries of Rule 1** (Lemma 14.36, `PlusRootC1Facts`) at the key program `c1KeyFinP'`, the
decoder data `c1ExFinQP`, the items and the last leg `c1ItemsFQ`, `c1TailFQ`, the shortened arrangement codes printed
by `arrP` (`c1EntryArr_exists`) and the bank program `c1BankP` of a bank of `c1BankSeamTop_exists`, with the colour mask
`c1EntryQsP` and the prescription program `c1PresEntryP`. -/
theorem plusRootC1Facts_at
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
    (hlam : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
        tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x, t) = flatten 𝐂 r.program l)
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (s₀ : (𝐓𝐃).sorts) [NeZero r']
    (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X))
      (prodBitEncoding (InputBits D) NB) (arrItemsBits (𝐏).R.letters (c1SharedN X) (c1ArrDn X)))
    (harr : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (lam : Option (Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p lam b →
            arrP.run (x, t) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 r.program 𝐥𝐨 b, [[]])).1 ∧
              ArrCode.Bnd (c1ArrDn X) (c1SharedN X) (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 r.program 𝐥𝐨 b, [[]])))
    {nb : ℕ} [NeZero nb] (brep : Fin nb → (𝐌).LMat)
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
      (prodBitEncoding (prodBitEncoding (InputBits D) NB)
        (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    (nodesL : Program (Input D × ℕ) (List (NTok (𝐔).letters (𝐔).signature.coupons (plusBndN X (c1SharedN X))))
      (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X (c1SharedN X)) (S₀ := (𝐔).signature))))
    (noneF : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X) → Equiv.Perm 𝐕 → Fin nb)
    (lamTop : Fin nb → 𝐆)
    (hsome : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p (some l) b →
            ∀ {u w : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (pΛ : List ℕ),
              CExpr.expandVars 𝐗 (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) = some (⟨u, w, eΛ⟩, pΛ) →
              nodesL.run (x, t) = preN (plusBndN X (c1SharedN X)) eΛ ∧ Narrow (plusBndN X (c1SharedN X)) eΛ ∧
              ∀ (ρ : Equiv.Perm 𝐕) (qs : List Bool)
                (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
                ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
                    Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                      (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
                      (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
                  ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
                    𝐋𝐌𝐚 u ρ ((𝐔).toMirrors (dropReads (fun j => qs.getD j false) eΛ))
                      ((𝐔).labelsToMirrors (dropReads (fun j => qs.getD j false) eΛ) μ) = c • brep ⟨_, h⟩)
    (hnone : ∀ (B : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X)) (ρ : Equiv.Perm 𝐕),
        ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
          𝐋𝐌𝐚 (c1SrcOf 𝐄𝐦 B) ρ (Expr.id (S := 𝐄𝐦) (c1SrcOf 𝐄𝐦 B)) (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms) =
            c • brep (noneF B ρ))
    (htopSome : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p (some l) b →
            ∀ {u w : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (pΛ : List ℕ),
              CExpr.expandVars 𝐗 (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) = some (⟨u, w, eΛ⟩, pΛ) →
              nodesL.run (x, t) = preN (plusBndN X (c1SharedN X)) eΛ ∧ Narrow (plusBndN X (c1SharedN X)) eΛ ∧
              ∀ (ρ : Equiv.Perm 𝐕) (qs : List Bool)
                (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
                ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
                    Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                      (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
                      (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
                  lamTop ⟨_,h⟩ = Expr.top (dropReads (fun j => qs.getD j false) eΛ) μ)
    (htopNone : ∀ B ρ, lamTop (noneF B ρ) = 1) :
      PlusRootC1Facts X H ep (plusIsAP X) 𝐊𝐅 words x₀ hK hKp hM h12 s₁ arrP
        (c1BankP X r' bankQ nodesL noneF arrP (c1EntryQsP X H)
          (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀))
        (c1ExFinQP X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) (c1HidQ1P X H) s₀ Kp M) brep
        (c1ItemsFQ X r₁ r₂ s₀) (c1TailFQ X r₁ r₂ s₀) lamTop := by
  unfold PlusRootC1Facts
  refine ⟨?_, ?_⟩
  · intro x r root h t ht p l b hδ
    obtain ⟨ha1, ha2⟩ := harr x r root h t ht p (some l) b hδ
    refine ⟨ha1, ha2, ?_⟩
    intro tT hT hex w eΛ₀ eb₀ he₀ Q hQ harr'
    obtain ⟨numOf, hnum, hit, hta⟩ := plusC1_hprog_some X H ep legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H)
      words x₀ hK hKp hM h12 s₁ hpair hβ hep hlp hjs hD hMB hKB h ht hδ tT hT (dfl r tT.toOn) s₀
      (c1CapLegP₀_legs X H words h tT ht hδ)
    obtain ⟨hcode, hnm, -⟩ := plusC1_hprog_final X H ep legPosP lamC csP posP kD fP jsD words x₀ hK hKp hM h12 s₁
      hpair hβ hep hlp hjs hD hMB hKB h ht hδ tT hT (dfl r tT.toOn) s₀ hex eΛ₀ eb₀ he₀
    obtain ⟨tD0, hroot0, -, hrd⟩ := plusRootRunOf_eq X H.concrete
      (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
      (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X)
        (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod))
        seamCtrA seamCtrI))
      (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
    have hdΔ : plusRunDisc' X H.concrete (plusSeamCands X) x = tD0.Δ :=
      Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hroot0)
    have hc : (rd x r tT).c = 𝐜𝐫 x r := by
      rw [hrd, hdΔ]
      rfl
    have hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
        (∀ j : Fin (𝐭𝐃 x r tT).ps.length, (𝐭𝐃 x r tT).ps.get j ≠ i + 1 + hex.choose.o) →
        (∃ y, (𝐓𝐋𝐔).kindAt 1 (𝐭𝐃 x r tT).E (i + 1 + hex.choose.o) = .reader y) →
          ∃ m ∈ c1HidTurns (𝐖𝐂 x r tT) (𝐂𝐐 x r tT) hex.choose.o (Expr.arity eΛ₀),
            (𝐖𝐂 x r tT).getD m 0 = i + 1 + hex.choose.o := by
      intro i hi hdrop hnv hrdr
      have key := c1HidTurns_cover_split X (R := 𝐑) (ex := 𝐞𝐱) (concreteCat X) r.program
        (ws := runWs X Cp r) (c := (rd x r tT).c) (hE := (𝐭𝐃 x r tT).hE) (plusHidOn X r (𝐭𝐃 x r tT))
        hex.choose_spec.2 eΛ₀ eb₀ he₀ Q hQ i hi hdrop hnv hrdr
      rw [← hc]
      exact key
    have hpres := c1PresEntryP_run X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀ s₁ hlp hlam hjs hD hMB hKB
      h ht hδ tT hT hex eΛ₀ eb₀ he₀
    have hqs := c1EntryQsP_hqs_root X H s₁ h ht hδ tT hex eΛ₀ eb₀ he₀ Q hQ
    let C0 : Fin r' → Fin (𝐭𝐃 x r tT).ps.length → Fin 𝐝𝐋 := c1CodeF X r₁ r₂ (𝐊𝐅.run (𝐲 x t ht)).2.length (𝐓𝐈 x t ht).length
          (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1)
    let N0 : Fin r' → ℕ → Fin 𝐝𝐋 := c1NameF X r₁ r₂ (c1Q1Atoms X (𝐐 x t ht)).length (𝐊𝐅.run (𝐲 x t ht)).2.length
          (𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐒 x r root tT (𝐋𝐭 x t ht).2.1)) ((c1HidLJP X H).run (𝐲 x t ht))
          (((c1HidQ1P X H).run (𝐲 x t ht)).map fun e => c1StartSort X tT s₀ e.2) s₀ hex.choose.o
    let wc := 𝐖𝐂 x r tT
    let js := c1HidTurns wc (𝐂𝐐 x r tT) hex.choose.o (Expr.arity eΛ₀)
    let NM0 := fun l' m => N0 l' (wc.getD m 0)
    refine ⟨wc, js, C0, NM0,
      numOf, hcov, hcode, hnm, hnum, hit, hta, ?_, ?_⟩
    · exact c1BankP_hLm_some X H r' brep bankQ nodesL noneF arrP (c1EntryQsP X H)
        (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀) hsome (plusHidOn X) (x := x) (r := r) (root := root) (t := t) (p := p) (l := l) (b := b) h ht hδ hex eΛ₀ eb₀ he₀ Q
        𝐡𝐰 𝐥𝐰 b harr' C0 N0 wc js NM0 hqs hpres hcov (fun _ _ _ => rfl)
    · exact c1BankP_hTop_some X H r' lamTop bankQ nodesL noneF arrP (c1EntryQsP X H)
        (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀) htopSome (plusHidOn X) (x := x) (r := r) (root := root) (t := t) (p := p) (l := l) (b := b) h ht hδ hex eΛ₀ eb₀
        he₀ Q 𝐡𝐰 𝐥𝐰 b harr' C0 N0 wc js NM0 hpres hcov (fun _ _ _ => rfl)
  · intro x r root h t ht p b hδ
    obtain ⟨ha1, ha2⟩ := harr x r root h t ht p none b hδ
    refine ⟨ha1, ha2, fun tT hT _ => ?_,
      c1BankP_hLm_none X H r' brep bankQ nodesL noneF arrP (c1EntryQsP X H)
        (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀) hnone ht hδ ha1 ha2,
      c1BankP_hTop_none X H r' lamTop bankQ nodesL noneF arrP (c1EntryQsP X H)
        (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀) htopNone ht hδ⟩
    refine plusC1_hprog_none X H ep legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) words x₀ hK hKp hM h12 s₁
      hpair hβ hep hlp hjs hMB hKB h ht hδ tT hT (dfl r tT.toOn) s₀ c1ExtNone ?_
    intro tD hΔ
    unfold c1CapLegP₀
    exact (Classical.choose_spec (capLegP_exists X H)) h tT tD hΔ
      (fun zT => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT)
      c1ExtNone c1ExtNone c1ExtNone ht hδ

end SymPlGH.Paper.Section14Record
