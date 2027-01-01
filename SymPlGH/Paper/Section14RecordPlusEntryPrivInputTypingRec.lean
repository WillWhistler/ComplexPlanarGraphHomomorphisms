module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete
public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupValuePrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesChains
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesFlow
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsLifts
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesPlus

/-!
# The typing data of the inputs of the transports of the private entry at the closed record of an outcome
(Lemmas 14.34, 14.37 and 14.43)

At the closed record of an outcome of the run and a tuple, with the starts of the labels read at the start readers of
the route over the program of the evaluation expression at the marks of the variables:

* the twists of the decorations printed at the tuple type every node that some twist types
  (`privInTyping_hκ`, Lemma 12.4 through the typing table);
* the start of a label `(v, 0)` of a reader variable `v` has the sort of the typed letter of the leaf of `v`
  (`privInTyping_hst`);
* the tuple at a reader variable `v` is the slot that the reading of the printed marks starts the label `(v, 0)` at,
  for every letter of the sort of the typed letter of the leaf of `v`, when the tuple reads in range
  (`privInTyping_hstart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge

open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐁𝐊" => routeBanks X
set_option hygiene false in
local notation "𝐄𝐃" => privKitED X NT (Cp := Cp)
set_option hygiene false in
local notation "𝐢𝐧" => projectFirst recordData (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐭𝐨𝐤𝐏" => (edToksP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
local notation "𝐩𝐝𝐏" => ((projectSecond compressBits decoProgramBits).comp 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
local notation "𝐰𝐬𝐏" => (edWsP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
local notation "𝐋𝐯𝐏" => valListP 𝐩𝐝𝐏 pdP dvP cvP memP
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
set_option hygiene false in
/-- The values of the base of leaves at the printed list of values at the record and the tuple. -/
local notation "𝐩𝐯" => pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul
  (leafBase (𝐋𝐯𝐏.run (r, y)).length) (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (𝐋𝐯𝐏.run (r, y)))
set_option hygiene false in
/-- The start readers of the route at the marks of the variables. -/
local notation "𝐬𝐭𝐚" => routeStart 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) (varMarks (nVars (𝐞𝐯)), [])
  (labelDefault (𝐗) (𝐄𝐃.run r).2)

/-- **The printed tokens are those of the evaluation expression** at the closed record of an outcome. -/
theorem privInTyping_tok {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (y : List (Fin 𝐝)) :
    𝐭𝐨𝐤𝐏.run (r, y) = (𝐞𝐯).tokens := by
  have hrun := privKitED_run X NT H x h
  have h1 := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.1.tokens) hrun
  simp only [edToksP, Program.comp_run, projectFirst_run, EvenProg.tokensP_run]
  exact h1

/-- **The printed marks are the marks of the variables** at the closed record of an outcome. -/
theorem privInTyping_sta {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (y : List (Fin 𝐝)) :
    (privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, y) = varMarks (nVars (𝐞𝐯)) :=
  privTupMarksP_run X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏 (𝐞𝐯) (r, y) (privInTyping_tok X NT H x h y)

set_option maxHeartbeats 4000000 in
/-- **The twists of the decorations printed at a tuple type every node that a twist types** (Lemma 12.4, through the
typing table; Lemma 14.37): at the closed record of an outcome, at the start readers of the route over the program of
the evaluation expression at the marks of the variables, and at the twists of the values of the base of leaves at the
printed list of values. -/
theorem privInTyping_hκ {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (y : List (Fin 𝐝)) :
    ∀ i u, TypesNode 𝐓𝐋𝐔 (𝐗).letterOf 𝐬𝐭𝐚 (fun g => (𝐩𝐯 g).right) (𝐄𝐃.run r).2 i u →
      TypesNode 𝐓𝐋𝐔 (𝐗).letterOf 𝐬𝐭𝐚 (fun g => (𝐩𝐯 g).right) (𝐄𝐃.run r).2 i
        (((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, y)).getD i 1) := by
  intro i u hu
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hrun := privKitED_run X NT H x h
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  obtain ⟨m, hm⟩ := rec_hws (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl
    (𝐫𝐤) (𝐬𝐭) _ r hflat r hrun
  have hports : (𝐞𝐯).PortsBelow (𝐰𝐬𝐩).length := Record.evalWith_portsBelow_kit X 𝐁 𝐁𝐊 (𝐫𝐤) (𝐬𝐭) r hwt hcov
  rw [privTupKappaP_getD X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏 (𝐞𝐯)
    (varMarks (nVars (𝐞𝐯)), []) (r, y) (privInTyping_tok X NT H x h y) rfl i]
  have hws : 𝐰𝐬𝐏.run (r, y) = 𝐰𝐬𝐩 ++ m := by
    simp only [edWsP, Program.comp_run, projectFirst_run, CompileProg.eraseProgram_run]
    exact hm
  have hpd : 𝐩𝐝𝐏.run (r, y) = (𝐄𝐃.run r).2 := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run]
  have htw : (fun g => ((privTupTwP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, y)).getD g 1) = fun g => (𝐩𝐯 g).right :=
    funext fun g => privTupTwP_getD X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 (r, y) g
  rw [hws, hpd, htw, routeStart_append 𝐓𝐋𝐔 (𝐗) m (𝐞𝐯) hports]
  exact kappaList_types 𝐓𝐋𝐔 (𝐗) _ _ _ i u hu

/-- **The lift offset of a reader variable and the typed letter of its leaf** at the closed record of an outcome: the
variable `v` of a reader letter `x₀` has a letter `b` and a lift `π` at the lifts of the route over the program of the
evaluation expression, and the typed letter of the leaf at `x₀` is `b` at `π`. -/
theorem privInTyping_offset {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {x₀ : ℕ × ℕ} {v : ℕ}
    {a : Fin (plusTDatum X 𝐑 𝐱).letters} (hv : (x₀, v) ∈ varLetters (𝐞𝐯) 0 0)
    (ha : LeafEntry 𝐓𝐋𝐔 (inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a) :
    v < nVars (𝐞𝐯) ∧ ∃ (b : Fin (plusRD X 𝐑 𝐱).letters) (π : Equiv.Perm 𝐕),
      (CExpr.varKinds (𝐞𝐯))[v]? = some (some b) ∧
      (CExpr.liftOffsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯))[v]? = some (some b, π) ∧ a = 𝐓𝐋𝐔.lo π b := by
  obtain ⟨-, hvlt, b, hb⟩ := varKinds_of_varLetters (𝐞𝐯) 0 0 hv
  simp only [Nat.zero_add, Nat.sub_zero] at hvlt hb
  have hkv := varKinds_eq_offsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯)
  have hvl : v < (CExpr.liftOffsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯)).length := by
    rw [← List.length_map (f := Prod.fst), ← hkv]
    exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨⟨o, π⟩, hx⟩ : ∃ p, (CExpr.liftOffsets 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) (𝐞𝐯))[v]? = some p :=
    ⟨_, List.getElem?_eq_getElem hvl⟩
  have ho : o = some b := by
    have := hb
    rw [hkv, List.getElem?_map, hx] at this
    simpa using this
  subst ho
  have hE := evalClosed_spec X H x h
  exact ⟨hvlt, b, π, hb, hx,
    leafEntry_eq_of_liftKind 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) hE _ hv ha (liftKind_var_of_offset 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩) hE hx)⟩

/-- **The start of a label `(v, 0)` of a reader variable has the sort of the typed letter of its leaf** at the closed
record of an outcome, at the start readers of the route over the program of the evaluation expression at the marks
of the variables. -/
theorem privInTyping_hst {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ x₀ (lab : ℕ × ℕ) a, lab.2 = 0 → (x₀, lab.1) ∈ varLetters (𝐞𝐯) 0 0 →
      LeafEntry 𝐓𝐋𝐔 (inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a →
      (plusTDatum X 𝐑 𝐱).letterSort (𝐓𝐋𝐔.lo (𝐬𝐭𝐚 lab).1 (𝐬𝐭𝐚 lab).2) = (plusTDatum X 𝐑 𝐱).letterSort a := by
  rintro x₀ ⟨v, i⟩ a h0 hv ha
  simp only at h0 hv
  subst h0
  obtain ⟨hvlt, b, π, -, hx, rfl⟩ := privInTyping_offset X H x h hv ha
  have hst : 𝐬𝐭𝐚 (v, 0) = (π, b) := by
    simp [routeStart, find?_varMarks (nVars (𝐞𝐯)) hvlt, hx]
  rw [hst]

/-- **The tuple at a reader variable is the start slot of its label** at the reading of the printed marks, at every
letter of the sort of the typed letter of the leaf of the variable (Lemma 14.34), when the tuple reads in range. -/
theorem privInTyping_hstart {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (y : List (Fin 𝐝))
    (hRR : ReadsRange (𝐞𝐯) y) :
    ∀ x₀ v (a₀ : Fin (plusTDatum X 𝐑 𝐱).letters) (a : Letter) (l : Equiv.Perm 𝐕),
      (x₀, v) ∈ varLetters (𝐞𝐯) 0 0 →
      LeafEntry 𝐓𝐋𝐔 (inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a₀ →
      (plusTDatum X 𝐑 𝐱).letterSort (𝐓𝐋𝐔.lo l ((𝐗).letterOf a)) = (plusTDatum X 𝐑 𝐱).letterSort a₀ →
      (y[v]?).map Fin.val = some ((marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
        ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, y)) y (privTupVals₀ X 𝐁 𝐁𝐊)).start (v, 0)
          ((𝐗).letterOf a)).val := by
  intro x₀ v a₀ a l hv ha hs
  obtain ⟨hvlt, b, π, hb, -, rfl⟩ := privInTyping_offset X H x h hv ha
  have hyv : v < y.length := by rw [hRR.1]; exact hvlt
  have hlt := hRR.2 v b hb
  rw [List.getElem?_eq_getElem hyv] at hlt
  simp only [Option.map_some, Option.getD_some] at hlt
  have hrc : (plusRD X 𝐑 𝐱).readerCount b = (plusRD X 𝐑 𝐱).readerCount ((𝐗).letterOf a) := by
    calc (plusRD X 𝐑 𝐱).readerCount b = (plusTDatum X 𝐑 𝐱).readerCount (𝐓𝐋𝐔.lo π b) :=
          (plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routePerm X) π b).symm
      _ = (plusTDatum X 𝐑 𝐱).slots ((plusTDatum X 𝐑 𝐱).letterSort (𝐓𝐋𝐔.lo π b)) :=
          RecordDatum.readerCount_eq_slots _ _
      _ = (plusTDatum X 𝐑 𝐱).slots ((plusTDatum X 𝐑 𝐱).letterSort (𝐓𝐋𝐔.lo l ((𝐗).letterOf a))) := by rw [hs]
      _ = (plusTDatum X 𝐑 𝐱).readerCount (𝐓𝐋𝐔.lo l ((𝐗).letterOf a)) :=
          (RecordDatum.readerCount_eq_slots _ _).symm
      _ = (plusRD X 𝐑 𝐱).readerCount ((𝐗).letterOf a) :=
          plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routePerm X) l _
  have hlt' : (y[v]).val < (plusRD X 𝐑 𝐱).readerCount ((𝐗).letterOf a) := lt_of_lt_of_eq hlt hrc
  rw [privInTyping_sta X NT H x h y]
  simp only [marksReading, lookup_varMarks _ _ hvlt, Option.bind_some, List.getElem?_eq_getElem hyv,
    Option.map_some, EvenProg.startSlot, hlt', ↓reduceDIte]

end Kit

end SymPlGH.Paper.Section14Record
