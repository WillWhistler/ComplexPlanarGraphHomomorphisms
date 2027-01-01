module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRest
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeCaps
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksPlus
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksPrinted
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksRoute
public import SymPlGH.Paper.Section14RecordPlusEntryAddedValuesProg
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesPrintedKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalClosedKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootLensKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Paper.Section14RecordPlusPrintedExpansions
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBackKit

/-!
# The alternatives of the conversion of the tuples at the inputs of the run (Lemma 14.37)

At the matrix of the datum the tuples of labels of `D⁺` are converted to tuples of labels of the private expression of
an input (`privWsI`, `privCI`) by one program (`privConvP`): it reads the sources and the forced labels of the sites of
the comparison of `D⁺` with the evaluation expression of the record of the outcome (`privSrcsKP`, `privForcedKP`), and
proposes at every added position the value printed at the leg read backwards of its rank (`addedValsP`). At every
outcome of the run its alternatives hold over the expansion with unread rail caps and the island table of the probes
(`privAlternatives_run`): they hold over the expansion with the island table of the evaluation
(`privateAlternatives_evalWith_kit_closed`), the private expression vanishing off the printed values
(`liftSum_evalWith_eq_zero_of_chains_plus`); the caps of the rail have the values of the genuine caps
(`privateAlternatives_withCaps`); the two island tables agree at the tables of the evaluation expression
(`expandVars_evalWith_tableI`); and the private expression of the input has the expansion of the evaluation expression
(`rec_hexpP0`). The alternatives depend on the private expression only through its expansion
(`privateAlternatives_of_expandVars_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
open scoped BigOperators
open SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## The alternatives depend on the private expression through its expansion -/

/-- **The alternatives of a conversion pass to a private expression with the same expansion**, at any expansion of
it. -/
theorem privateAlternatives_of_expandVars_eq {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx}
    {wsOf wsOf' : Ctx → WordProgram} {cOf cOf' : Ctx → CExpr Q.R.signature} {Xe Xe' : CompressedExpansion Q.R.signature}
    {wsPub : WordProgram} {cPub : CExpr Q.R.signature} {x : Ctx}
    {φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels)))}
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} {hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps)}
    (hx : CExpr.expandVars Xe (wsOf x) (cOf x) = CExpr.expandVars Xe' (wsOf' x) (cOf' x))
    (halt : PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub cPub x φL hE) :
    PrivateAlternatives (wsOf := wsOf') (cOf := cOf') Xe' wsPub cPub x φL hE := by
  intro z
  have hz := halt z
  revert hz
  cases φL.run (x, List.ofFn z) with
  | none => exact id
  | some t =>
      rintro ⟨E', ps', hE', ht, heq⟩
      have hE'' : CExpr.expandVars Xe' (wsOf' x) (cOf' x) = some (⟨[], [], E'⟩, ps') := hx.symm.trans hE'
      refine ⟨E', ps', hE'', ht, heq.trans ?_⟩
      have hsel : CExpr.selectOf Xe (wsOf x) hE' = CExpr.selectOf Xe' (wsOf' x) hE'' := by
        ext j
        rfl
      rw [hsel]

/-! ## The two island tables at the tables of the evaluation expression -/

/-- The first match of a list of pairs is the first match of their first members when no second member matches. -/
theorem findSome?_flatMap_pair {α β γ : Type} (f : β → Option γ) (a b : α → β) :
    ∀ L : List α, (∀ y ∈ L, f (b y) = none) →
      (L.flatMap fun y => [a y, b y]).findSome? f = (L.map a).findSome? f
  | [], _ => rfl
  | y :: L, h => by
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append, List.findSome?_cons]
      cases f (a y) with
      | some c => rfl
      | none =>
          simp only [h y (List.mem_cons_self ..)]
          exact findSome?_flatMap_pair f a b L fun y' hy' => h y' (List.mem_cons_of_mem _ hy')

section Tables

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **The closure entries of the two island tables agree** at a table whose input word reads only undualled letters at
the closure labels: the closures at the undualled strings have no entry there. -/
theorem kitCloseTable_eq_I {l : ℕ} {u v : Word} (hu : coreCloseL 𝐤 l = true → ∀ a ∈ u, a.2 = true) :
    kitCloseTable X B V l u v = kitCloseTableI X B V l u v := by
  unfold kitCloseTable kitCloseTableI kitCloseKeys kitCloseKeysI
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.findSome?_append]
  have hU : ∀ s, ∀ b ∈ V.banks s,
      (fun p : ℕ × PlusKey => if p.1 = l then plusCouponAt X 𝐑 𝐱 (keyAt X 𝐑 𝐱 p.2 u v) u v else none)
        (kitCloseLabel X B V s b, closureKeyU X B V s b false) = none := by
    intro s b hb
    dsimp only
    split_ifs with hl
    · subst hl
      cases hpx : plusCouponAt X 𝐑 𝐱 (keyAt X 𝐑 𝐱 (closureKeyU X B V s b false) u v) u v with
      | none => rfl
      | some x =>
          exfalso
          obtain ⟨k, hk, -⟩ := Option.bind_eq_some_iff.mp hpx
          unfold keyAt at hk
          split_ifs at hk with hkey
          have hw := hkey.2
          simp only [plusWords, closureKeyU, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hw
          have hcl := kitCloseLabel_closeL X B V s hb
          have hM := hu hcl
          rw [← hw.1, V.bankWord s b hb] at hM
          simp [WordNode.dualWord] at hM
    · rfl
  rw [findSome?_flatMap_pair _ _ _ _ (hU false), findSome?_flatMap_pair _ _ _ _ (hU true)]

/-- **The island tables of the probes and of the evaluation agree** at a table whose input word reads only undualled
letters at the closure labels. -/
theorem kitIslandTable_eq_I {l : ℕ} {u v : Word} (hu : coreCloseL 𝐤 l = true → ∀ a ∈ u, a.2 = true) :
    kitIslandTableI X B V l u v = kitIslandTable X B V l u v :=
  kitIslandTableI_eq_of_close X B V (kitCloseTable_eq_I X B V hu)

/-- **The evaluation tables of `D⁺` over the two island tables agree** at the transport label and at a table whose input
word reads only undualled letters at the closure labels. -/
theorem plusEvalTableT_I_eq {l : ℕ} {u v : Word}
    (h : l = plusTrLabel X 𝐑 ∨ (coreCloseL 𝐤 l = true → ∀ a ∈ u, a.2 = true)) :
    plusEvalTableT X 𝐑 𝐱 (kitIslandTableI X B V) l u v = plusEvalTableT X 𝐑 𝐱 (kitIslandTable X B V) l u v := by
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rw [plusEvalTableT_tr, plusEvalTableT_tr]
  · rw [plusEvalTableT_ne _ _ _ _ hl, plusEvalTableT_ne _ _ _ _ hl]
    exact kitIslandTable_eq_I X B V (h.resolve_left hl)

/-- **The evaluation expression of a covered record expands alike over the two island tables**, at the evaluation
program and any rail. -/
theorem expandVars_evalWith_tableI (K : RecordKit) (r : Record) (hcov : r.Covered (plusCatalogue X B V) K)
    (hold : PlusCatalogue.OldWords (plusCatalogue X B V) r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program) (starts : ℕ → ℕ → ℕ → Bool)
    (rail : Letter → Bool) :
    CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
        (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail
        (plusIslandTableI X B V))
      (Record.evalProgram (plusCatalogue X B V) (kitEvalData X B V) K r)
      (Record.evalWith (plusCatalogue X B V) (kitEvalData X B V) K starts r).2 =
    CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
        (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail
        (plusEvalTableT X 𝐑 𝐱 (kitIslandTable X B V)))
      (Record.evalProgram (plusCatalogue X B V) (kitEvalData X B V) K r)
      (Record.evalWith (plusCatalogue X B V) (kitEvalData X B V) K starts r).2 := by
  have hT := kit_evalTables_closeWords X B V K r hcov hold hin
    (Record.fwdOut (plusCatalogue X B V) K r) starts
    (Record.evalProgram (plusCatalogue X B V) (kitEvalData X B V) K r) ⟨[], (List.append_nil _).symm⟩
  exact expandVars_congr_tables _ _ rail _ _ _ _
    (tablesAll_imp (fun l s t hq => plusEvalTableT_I_eq X B V hq) _ hT)

end Tables

/-! ## The conversion at the inputs of the run -/

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
/-- The banks of the route. -/
local notation "𝐕" => routeBanks X
/-- The catalogue of the route kit. -/
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
/-- The data of the route kit. -/
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
/-- The evaluation data of the route kit. -/
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
/-- The record kit of the route. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The dual letters of the datum. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
/-- The private expansion. -/
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
      (plusIslandTableI X (routeBlocks X) (routeBanks X))
/-- The island table of the evaluation. -/
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
/-- The lifted letters of the expansion. -/
local notation "𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The regular algebra of the typed datum. -/
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The passages of the lifted letters. -/
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The coupon matrices of the route. -/
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The twisted resolution of the lists. -/
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusTwist X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The lifted readers. -/
local notation "𝚯" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).liftedReader
  (fun a => (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).readerCount a)
  (fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ _ _ l a)
/-- The island sites of the forced coupons of the kit. -/
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
/-- The transport label. -/
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The private variables of the public variables at the record kit of the route. -/
local notation "𝐯𝐏" => privVarKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The private variables of the public variables of a record. -/
local notation "𝐯𝐨" => fun v => (𝐯𝐏).run (v, r)
/-- The starts of the runs of a record. -/
local notation "𝐒𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
/-- The starts with readers on the legs read backwards. -/
local notation "𝐀𝐒" => Record.addStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r)
/-- The sites of the comparison of `D⁺` with the evaluation expression of a record. -/
local notation "𝐬𝐟" => siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).1 𝐋𝐭 𝐢𝐬𝐥 (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).2 (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2

/-- The sources of the sites of the record of the outcome of an input, as a program. -/
abbrev privSrcI (H : Section14ConcreteParts X Cp W) :
    Program (Input D) (List (Option ℕ)) (InputBits D) (listBitEncoding (optionBitEncoding NB)) :=
  (privSrcsKP X 𝐁 𝐕 (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).comp
    (privRecP X H)

/-- The forced labels of the sites of the record of the outcome of an input, as a program. -/
abbrev privForcedI (H : Section14ConcreteParts X Cp W) :
    Program (Input D) (List (Option (Fin 𝐐.labels))) (InputBits D)
      (listBitEncoding (optionBitEncoding (finBitEncoding 𝐐.labels))) :=
  (privForcedKP X 𝐁 𝐕 (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).comp
    (privRecP X H)

/-- **The values proposed at the private positions** of the record of the outcome of an input: the values printed at
the legs read backwards of their ranks, as a program on the queries. -/
abbrev privValsI (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels) :=
  addedValsP 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (datumLetterOfP X) (datumLetterOfP_run X)
    (plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod))
    (plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)) (datumWlP X)
    (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) 𝐊.arity a₀ dflt (InputBits D) (privRecP X H)
    (privSrcI X H)

/-- **The conversion of the tuples of labels of `D⁺` at the inputs of the run**: reject a tuple missing a forced label
of the sites of the record of the outcome, and otherwise fill the kept positions from the tuple and the added ones with
the values printed at the legs read backwards of their ranks. -/
def privConvP (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels) :
    Program (RecordEntryQuery (Input D) 𝐐.labels) (Option (List (Fin 𝐐.labels))) (recordEntryQueryBits (InputBits D))
      (optionBitEncoding (listBitEncoding (finBitEncoding 𝐐.labels))) :=
  conversionP dflt (privSrcI X H) (privForcedI X H) (propOfValsP (privValsI X H a₀ dflt))

set_option maxHeartbeats 8000000 in
/-- **The alternatives of the conversion at every outcome of the run** (Lemma 14.37): the conversion `privConvP` of
the tuples of labels of `D⁺` into tuples of labels of the private expression of the input, expanded with unread rail
caps and the island table of the probes. -/
theorem privAlternatives_run (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {E : OExpr 𝐐.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐐.X (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).1 (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).2 = some (⟨[], [], E⟩, ps)) :
    PrivateAlternatives (wsOf := privWsI X NT H) (cOf := privCI X NT H) 𝐗 (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).1
      (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).2 x (privConvP X H a₀ dflt) hE := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, hroot, hs0, ht0⟩ := outcome_facts 𝐂 𝐊 hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hb : Backward r.program := hinv.backward
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hl := plusCatalogue_wordsListed X 𝐁 𝐕 r.program
  have hold := kit_oldWords X 𝐁 𝐕 r.program
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hc := plusRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hrec : (privRecP X H).run x = r := privRecP_run X H h
  have readers_complete : ∀ l a, ∑ i, 𝚯 l a i = 1 := fun l a => (𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 𝐊 r
  -- the private expression over the island table of the evaluation, from the match at the starts of the runs
  obtain ⟨E', ps', hE', hsl, hfl, -, -⟩ := matchAt_plusWith_evalWith_kit X 𝐊 hK r hb hwt hcov E ps hE
  -- the match of `D⁺` with readers on the legs read backwards
  obtain ⟨Ep, psp, hEp⟩ := Record.plusWith_closes 𝐂 𝐀𝐒 𝐊 r hl hold hwt hcov hroot ⟨hs0, ht0⟩
  -- the lengths of the sites
  have hlen : ∀ (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr 𝐐.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 𝐊 r) 𝐀𝐒) 𝐊 (r.exprLegs 𝐊) env i (.detached t w) =
        some (.comp incl rest) →
      evalIsland 𝐂 𝐄 𝐊 (𝐂.stdLegS r.program (Record.fwdOut 𝐂 𝐊 r) 𝐒𝐭) r i t w =
        some (.tensor (.identity (𝐂.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen (kitForced X 𝐁 𝐕) (wrapUnits rest) (decoderUnits core) := by
    intro env i t w incl rest r₁ tcl core hi hnode heval
    have hmi : r.exprs[i]? = some (.detached t w) := by
      rcases Nat.lt_or_ge i r.exprs.length with h' | h'
      · rw [List.getD_eq_getElem _ _ h'] at hi
        rw [List.getElem?_eq_getElem h', hi]
      · rw [List.getD_eq_default _ _ h'] at hi
        cases hi
    rw [← evalIsland_addStarts 𝐂 𝐄 𝐊 r 𝐒𝐭 hi] at heval
    exact kit_readsAligned_detached X 𝐊 r hb 𝐀𝐒 (startsAux_addStarts 𝐂 𝐊 r (startsAux_runStarts 𝐂 𝐊 r)) env i t w
      incl rest r₁ tcl core hi (hcov _ (List.mem_of_getElem? hmi)) hnode heval
  -- the programs of the sites read the sites of the record
  have hsrc : (privSrcI X H).run x = (𝐬𝐟).1 := by
    unfold privSrcI
    rw [Program.comp_run, hrec]
    exact privSrcsKP_run X (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hcov hroot hK hdec hsP
  have hforced : (privForcedI X H).run x = (𝐬𝐟).2 := by
    unfold privForcedI
    rw [Program.comp_run, hrec]
    exact privForcedKP_run X (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hcov hroot hK hdec hsP
  have hs : ((privSrcI X H).run x).length = ps'.length := by rw [hsrc]; exact hsl
  have hfr : ((privForcedI X H).run x).length = ps.length := by rw [hforced]; exact hfl
  -- the values proposed at the added positions
  set pvU := pvClosed 𝐂 𝐊 r (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 a₀ dflt with hpvU
  have htag : (plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)).run
      ((privRecP X H).run x) = (Record.plusTagged 𝐂 𝐊 ((privRecP X H).run x)).2 := by
    rw [hrec]
    exact plusTaggedP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) r hinv hf hl hold hcov hroot
  have hwith : (plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).run
      ((privRecP X H).run x) = (Record.plusWith 𝐂 (Record.runStarts 𝐂 𝐊 ((privRecP X H).run x)) 𝐊
        ((privRecP X H).run x)).2 := by
    rw [hrec]
    exact plusRunsP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) r hinv hf
      hl hold hcov hroot (datumLetterOfP_run X)
  have hflat : 𝐂.flat ((privRecP X H).run x).program = flatD (routeBlocks X).wl ((privRecP X H).run x).program := rfl
  have hbd : ∀ e ∈ ((privRecP X H).run x).exprs, match e with
      | .fixed _ s g => (legWord ((privRecP X H).run x).program s).length +
          (legWord ((privRecP X H).run x).program g).length ≤ 𝐊.arity
      | .fixedMap _ s g => (legWord ((privRecP X H).run x).program s).length +
          (legWord ((privRecP X H).run x).program g).length ≤ 𝐊.arity
      | _ => True := by
    rw [hrec]
    exact hinv.fixedArity
  have hvals : ∀ z : Fin ps.length → Fin 𝐐.labels,
      (privValsI X H a₀ dflt).run (x, List.ofFn z) = List.ofFn (addedVal (M := ps'.length) pvU (𝐬𝐟).1 z) := by
    intro z
    unfold privValsI
    rw [@addedValsP_run _ 𝐂 (routeBlocks X).wl 𝐊 _ (concPrincipal X) _ _ _ _ (concTL X) _ _ _ _ (concHτ X) 𝐜𝐨𝐝𝐞
      (datumLetterOfP X) (datumLetterOfP_run X)
      (plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod))
      (plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)) (datumWlP X)
      (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) 𝐊.arity a₀ dflt _ (InputBits D)
      (privRecP X H) (privSrcI X H) x (datumWlP_run X) hflat htag hwith hbd _ _ hs z, hrec, hsrc]
  -- the alternatives over the island table of the evaluation
  have halt₀ := privateAlternatives_evalWith_kit_closed X 𝐊 hK r hb
    (wsOf := fun _ => (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).1) (cOf := fun _ => (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2) x rfl rfl
    (privConvP X H a₀ dflt) more hmore hE hE' hwt hcov
    (fun z => some (addedVal (M := ps'.length) pvU (𝐬𝐟).1 z))
    (fun z => by
      unfold privConvP
      rw [conversionP_propOfVals dflt (privSrcI X H) (privForcedI X H) (privValsI X H a₀ dflt) x hs hfr
        (fun z => addedVal (M := ps'.length) pvU (𝐬𝐟).1 z) (fun z _ => hvals z) z, hsrc, hforced])
    (fun z _ hnone => by cases hnone)
    (fun z w hz hw t ht hne => by
      obtain rfl := Option.some.inj hw
      exact liftSum_evalWith_eq_zero_of_chains_plus X 𝐑 𝐱 𝐂 𝐄 𝐊 r pvU
        (printsLegs_concrete X H.concrete h a₀ dflt) (kitForced X 𝐁 𝐕)
        (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) 𝐋𝐭 𝐭𝐛𝐥 hK (kitForced_inclusion_letter X 𝐁 𝐕) (kitForced_eq X 𝐁 𝐕)
        (kit_readout_not_forced X 𝐁 𝐕) (plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕) hlen hc hsP hE hEp hE'
        (fun {u v} E ps hE => matchAt_plusWith_evalWith_kit X 𝐊 hK r hb hwt hcov E ps hE)
        (by
          rw [← evalWith_addStarts 𝐂 𝐄 𝐊 r 𝐒𝐭]
          exact fun {u v} E ps hE => matchAt_plusWith_evalWith 𝐂 𝐄 𝐊 r 𝐋𝐭 𝐢𝐬𝐥 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝚯 𝐭𝐛𝐥 more
            (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t) readers_complete
            (kitEvalTable_tr X 𝐁 𝐕) rfl 𝐀𝐒 hwt hcov hmore
            (fun _ _ _ g _ _ => flatW_mem_letters 𝐂 (legWord r.program g))
            (kit_entryGood_detached X 𝚯 readers_complete 𝐊 hK r hb more hmore 𝐀𝐒
              (startsAux_addStarts 𝐂 𝐊 r (startsAux_runStarts 𝐂 𝐊 r))) E ps hE)
        (fun n hn => hn) (plusCatalogue_transColour X 𝐁 𝐕) hcov hold (plusCatalogue_readoutWire_old X 𝐁 𝐕) z hz t ht
        hne)
  -- the caps of the rail
  have halt₁ := privateAlternatives_withCaps (Q := 𝐐) (wsOf := fun _ => (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).1)
    (cOf := fun _ => (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2) { 𝐐.X with table := 𝐭𝐛𝐥 } 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝚯
    (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t) readers_complete
    (plusTDatum X 𝐑 𝐱).comul (plusTDatum X 𝐑 𝐱).root (plusTDatum X 𝐑 𝐱).reading 1 (fun _ _ => rfl)
    (fun w => some (wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (routeRail X) w))
    (fun w e he => ⟨_, rfl, by
      obtain rfl := Option.some.inj he
      exact (value_wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (routeRail X) w).trans
        (value_wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (fun _ => false) w).symm⟩)
    _ _ x (privConvP X H a₀ dflt) hE halt₀
  -- the private expression of the input
  refine privateAlternatives_of_expandVars_eq ?_ halt₁
  have h1 : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) =
      CExpr.expandVars 𝐗 (Record.evalProgram 𝐂 𝐄 𝐊 r) (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2 := by
    rw [privWsI, privCI, privEDI_run_some X NT H h]
    exact rec_hexpP0 X 𝐁 𝐕 recordData (privKitED X NT (Cp := Cp)) (routeBlocks X).wl 𝐊 _ 𝐯𝐨 r rfl hwt hcov r
      (privKitED_run X NT H x h)
  have h2 := expandVars_evalWith_tableI X 𝐁 𝐕 𝐊 r hcov hold (Record.exprLegs_inProgram 𝐊 r hwt) 𝐒𝐭 (routeRail X)
  exact (h1.trans h2).symm

end Concrete

end SymPlGH.Paper.Section14Record
