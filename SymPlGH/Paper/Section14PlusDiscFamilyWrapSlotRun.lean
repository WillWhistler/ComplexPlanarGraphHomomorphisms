module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotName
public import SymPlGH.Paper.Section14PlusOneStartHolds

/-! The occurrence name at any labelled turn of the closed record, using the start of its run. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
local notation "𝐜𝐡" => LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭)
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))

set_option maxHeartbeats 8000000

/-- A turn at a labelled leaf has the actual occurrence name. -/
theorem plusWrapSlot_name_run {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) :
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
            ⟨(plusHiddenName (runWs X Cp r) t.hE (plusDiscTurns (runWs X Cp r) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ :=
  plusWrapSlot_name X S h t words dflt xz (plusOneStart_holds X S h ⟨_, _, t.hE⟩) hm hY hlab hxo hcar hz

/-- The prescribed number at the turn is the slot of the occurrence name. -/
theorem plusWrapSlot_name_prescribed {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (xz : ((𝐃).sortFrame (le_refl _) Finset.univ).Slot)
    {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    (a : Fin (𝐔).letters) (l : Equiv.Perm (ClassVariant D DL DR C))
    (hk : (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜)[m] = .reader ((𝐓𝐋𝐔).lo l a)) :
    ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
      (listHom (concHτ X).act (concHτ X).mul
            ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
            (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z)).1 = (𝐃).letterSort a' ∧
      (listHom (concHτ X).act (concHτ X).mul
            ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) Y xo.1 xo.2)
            (plusNu X r t.hE words dflt (plusStS X r t.hE words xz) Y z)).2.val =
        (plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (𝐰𝐜)[m] a).val := by
  obtain ⟨b, hb, _, hname⟩ := plusWrapSlot_name_run X S h t words dflt xz hm hY hlab hxo hcar hz
  refine ⟨b, hb, ?_⟩
  rw [hname]
  exact ⟨rfl, (plusWrapSlot_at_turn X r t words dflt hz a l hm hk).symm⟩


end SymPlGH.Paper.Section14Record
