module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKinds
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsNames
public import SymPlGH.Paper.Section14PlusFoldLabelMaps
public import SymPlGH.Paper.Section14MovingNamesClause
public import SymPlGH.Even.Direct.Route.RouteTextKinds

/-!
# The variable at the start of the run of a labelled leaf is a reader of the text (proof of Lemma 14.36)

At a closed record of the run, a labelled leaf of the program of `D⁺` that occurs in the diagram has a start of its
run (`Record.startFound_of`, `Record.startSteps_spec`), whose label is a variable read at a letter; such a variable
has the kind of a reader (`readerKind_of_varLetters`), it sits in the expanded text at its coordinate with that kind
(`kindIdx_vars`), and the kind at the lifts there is a reader (`liftKinds_reader_of_kindIdx`). So the slot key of the
start of the run of the leaf names a start of the layout (`plusSlotOf_startVar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

/-- **The start of the run of a labelled leaf that occurs is found**, with the label of a variable read at a
letter. -/
theorem startVar_varLetters {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    (hd : (𝐃𝐠).descOf Y ≠ []) :
    ∃ x₀, (x₀, Record.startVar 𝐂 𝐊 r Y) ∈ varLetters (Record.plusD 𝐂 𝐊 r) 0 0 := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  obtain ⟨hY', -, C', hC⟩ := descOf_rd_ne_nil hd
  have haux := Record.startFound_of hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩
    (plusRunInvW_closed hcl hplus.runs).1 hcl hplus.runs hflat hY' hlab hC
  obtain ⟨x₀, hseed, hv, -⟩ := Record.startSteps_spec hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩ hLW
    (legWiresC_closed hcl hplus.runs) hR hcl hplus.runs hflat hf ha hY' (isLetterNode_of_leaf hY) hC haux
  refine ⟨x₀, ?_⟩
  have e : Record.startVar 𝐂 𝐊 r Y = Record.startLabel 𝐂 𝐊 r x₀ := by
    unfold Record.startVar
    unfold Record.startSeed at hseed
    obtain ⟨⟨x₁, st⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hseed
    have hw' : Record.startWalkN 𝐂 𝐊 r Y = some (x₁, st) := hw
    rw [hw']
    rfl
  rw [e]
  exact hv

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- **A variable read at a letter of `D⁺` is a reader of the expanded text**, at every lift of its coordinate. -/
theorem reader_of_varLetters {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters (Record.plusD 𝐂 𝐊 r) 0 0) :
    ∃ (hj : v < ps.length) (b : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters),
      (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨v, hj⟩) =
        .reader b := by
  obtain ⟨-, a, ha₀⟩ := readerKind_of_varLetters _ 0 0 x₀ v hv
  have ha : (CExpr.varKinds (runText X Cp r))[v]? = some (some a) := ha₀
  have hF := kindIdx_vars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) hE
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hF
  have hvk : v < (CExpr.varKinds (runText X Cp r)).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at ha
    cases ha
  have hj : v < ps.length := by rw [← hlen]; exact hvk
  have hk := hget v hvk hj
  have hka : (CExpr.varKinds (runText X Cp r)).get ⟨v, hvk⟩ = some a := by
    rw [List.getElem?_eq_getElem hvk] at ha
    exact Option.some.inj ha
  rw [hka] at hk
  obtain ⟨b, hb⟩ := liftKinds_reader_of_kindIdx (𝐓𝐋𝐔) 1 E (ps.get ⟨v, hj⟩) a hk
  refine ⟨hj, b, ?_⟩
  unfold LiftedLetters.liftKindAt
  have hlt : (ps.get ⟨v, hj⟩) < ((𝐓𝐋𝐔).liftKinds 1 E).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rw [List.getElem?_eq_getElem hlt] at hb
  rw [List.get_eq_getElem]
  exact Option.some.inj hb

end SymPlGH.Paper.Section14Record
