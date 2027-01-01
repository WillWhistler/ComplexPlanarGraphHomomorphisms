module

public import SymPlGH.Paper.Section14PlusHidTurnIdx
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotName
public import SymPlGH.Paper.Section14PlusOneStartHolds

/-!
# The name of the run at a letter of a cup of the expansion at a labelled occurrence (Lemma 14.47, Lemma 14.55 (b))

At a closed record of the run, let the letter of a labelled leaf `Y` of the program at its occurrence `x` be a letter of
the target of a cup leaf of the text (a cup of the expansion). That letter carries a turn index
(`plusTurnIdxAt_cup`; a letter of the source of a cap likewise), and the name of the run at its turn coordinate is the image of the name `ν_Y` of the fold under
the bijection `a_x` (`plusWrapSlot_name`, the runs having one start): `plusHidLeafT_name` at every carrier,
`plusHidCupT_name`, `plusHidCapT_name`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))

set_option maxHeartbeats 8000000

/-- **The name of the run at a carrier of the expansion at a labelled occurrence** (Lemma 14.47, Lemma 14.55 (b)): at
a closed record of the run, when the letter of the labelled leaf `Y` at its occurrence `xo` carries a turn coordinate
of the text, it carries the turn index `m` (`plusTurnIdxAt`), and at every tuple of `Inv` the carrier has a typed letter
`a'` whose slot named by the name of the run at the turn coordinate of `m` is the image, under `a_xo`, of the name
`ν_Y` of the fold. -/
theorem plusHidLeafT_name {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hx : blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0 ∈ hidCarriers X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) 0) :
    ∃ m, plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0) =
        some m ∧ ∃ hm : m < (𝐰𝐜).length, ∀ {z : PlusTextTuple X r t}, plusInv (le_refl _) (𝐗) (𝐰) t.hE words z →
      ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
          (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
          (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
        ∃ h' : (plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val <
            (plusTDatum X (routeTyping X) (concExtra X)).slots
              ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul
              ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
                (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                  (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
              (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z) =
            ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
              ⟨(plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨m, hmeq⟩ := Option.isSome_iff_exists.mp (plusTurnIdxAt_of_mem hx)
  obtain ⟨hcar, hmT, -⟩ := plusTurnIdxAt_spec t.hE hmeq
  have hm : m < (𝐰𝐜).length := hmT
  refine ⟨m, hmeq, hm, fun {z} hz => ?_⟩
  exact plusWrapSlot_name X S h t words dflt xz (plusOneStart_holds X S h ⟨_, _, t.hE⟩) hm hY hlab hxo hcar hz

/-- **The name of the run at a letter of a cup of the expansion at a labelled occurrence** (Lemma 14.47, Lemma 14.55
(b)): at a closed record of the run, when the letter of the labelled leaf `Y` at its occurrence `xo` is a letter of the
target of the cup leaf at `o` of the text, it carries the turn index `m` (`plusTurnIdxAt`), and at every tuple of `Inv`
the carrier has a typed letter `a'` whose slot named by the name of the run at the turn coordinate of `m` is the image,
under `a_xo`, of the name `ν_Y` of the fold. -/
theorem plusHidCupT_name {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) {o : ℕ} {qa : ℕ × Bool}
    (hl : (o, CExpr.cup qa) ∈ leavesFrom (𝐜𝐭) 0)
    (hB : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).1 = o)
    (hi : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).2 < (portWordAt (𝐰) qa).length) :
    ∃ m, plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0) =
        some m ∧ ∃ hm : m < (𝐰𝐜).length, ∀ {z : PlusTextTuple X r t}, plusInv (le_refl _) (𝐗) (𝐰) t.hE words z →
      ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
          (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
          (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
        ∃ h' : (plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val <
            (plusTDatum X (routeTyping X) (concExtra X)).slots
              ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul
              ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
                (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                  (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
              (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z) =
            ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
              ⟨(plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  have e : blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0 = (o, (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).2) :=
    Prod.ext hB rfl
  exact plusHidLeafT_name X S h t words dflt xz hY hlab hxo (e ▸ mem_hidCarriers_cup hl hi)

/-- **The name of the run at a letter of a cap of the expansion at a labelled occurrence** (Lemma 14.47, Lemma 14.55
(b)): at a closed record of the run, when the letter of the labelled leaf `Y` at its occurrence `xo` is a letter of the
source of the cap leaf at `o` of the text, it carries the turn index `m` (`plusTurnIdxAt`), and at every tuple of `Inv`
the carrier has a typed letter `a'` whose slot named by the name of the run at the turn coordinate of `m` is the image,
under `a_xo`, of the name `ν_Y` of the fold. -/
theorem plusHidCapT_name {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) {o : ℕ} {qa : ℕ × Bool}
    (hl : (o, CExpr.cap qa) ∈ leavesFrom (𝐜𝐭) 0)
    (hB : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).1 = o)
    (hi : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).2 < (portWordAt (𝐰) qa).length) :
    ∃ m, plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0) =
        some m ∧ ∃ hm : m < (𝐰𝐜).length, ∀ {z : PlusTextTuple X r t}, plusInv (le_refl _) (𝐗) (𝐰) t.hE words z →
      ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
          (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
          (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
        ∃ h' : (plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val <
            (plusTDatum X (routeTyping X) (concExtra X)).slots
              ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul
              ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
                (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                  (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
              (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z) =
            ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
              ⟨(plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  have e : blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0 = (o, (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0).2) :=
    Prod.ext hB rfl
  exact plusHidLeafT_name X S h t words dflt xz hY hlab hxo (e ▸ mem_hidCarriers_cap hl hi)

end SymPlGH.Paper.Section14Record
