module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivAlternativesConcrete
public import SymPlGH.Paper.Section14RecordZstarGateFilled

/-!
# The gate of the carried positions and the vanishing off it at the inputs of the run (Lemma 14.37)

At the matrix of the datum the gate of the carried positions of the private expression of an input is one program
(`privZstarI`): it reads the sources and the forced labels of the sites of the comparison of `D⁺` with the evaluation
expression of the record of the outcome (`privSrcI`, `privForcedI`), reads the public tuple of a private tuple with the
forced values (`pubFill`), and compares the private tuple at every added position with the value printed at the leg
read backwards of its rank (`privZstarI_run`). Off the gate the partial sum of the lifted terms of the private
expression of the input vanishes at every tuple (`privOffZ_run`): the private expression of the input has the expansion
of the evaluation expression over the island table of the probes and the caps of the rail, whose partial sums are those
over the island table of the evaluation and the read caps (`expandVars_evalWith_tableI`, `liftEq_withCaps`); there the
evaluation expression vanishes off the values printed at the legs read backwards
(`liftSum_evalWith_eq_zero_of_chains_plus`), at the public tuple of the private tuple, which carries the forced values
and agrees with the private tuple at the kept positions (`pubFill_spec`).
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

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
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
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The program of the domain of an entry at a program of the expression with its decorated program. -/
local notation "𝐃𝐎𝐌" ed => plusDomP (𝐓𝐋𝐔) 𝐗 letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
  (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
    (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X 𝐑 𝐱) ρ k) ed

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **The gate of the carried positions of the private expression at the inputs of the run**: at the record of the
outcome of an input, the private tuple carries at every added position of the sites the value printed at the leg read
backwards of its rank, at the public tuple of the private tuple with the forced values. -/
def privZstarI (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels) :
    Program (Input D × List (Fin 𝐐.labels)) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐐.labels))) BB :=
  privZstarFP 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (datumLetterOfP X) (datumLetterOfP_run X)
    (plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod))
    (plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)) (datumWlP X)
    (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) 𝐊.arity a₀ dflt (InputBits D) (privRecP X H)
    (privSrcI X H) (privForcedI X H)

set_option maxHeartbeats 4000000 in
/-- **The gate at an input with an outcome**: it passes the private tuple `t` exactly when at every added position `j`
of the sites of the record `t` carries the value `pvClosed` at the leg of the rank of `j`, at the public tuple `pubFill`
of `t`. -/
theorem privZstarI_run (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels)
    (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : List (Fin 𝐐.labels)) :
    (privZstarI X H a₀ dflt).run (x, t) = true ↔
      ∀ j : ℕ, (𝐬𝐟).1[j]? = some none →
        t[j]? = some (pvClosed 𝐂 𝐊 r (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 a₀ dflt (pubFill dflt (𝐬𝐟).1 (𝐬𝐟).2 t)
          (addedRank (𝐬𝐟).1 j)) := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, hroot, -, -⟩ := outcome_facts 𝐂 𝐊 hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hl := plusCatalogue_wordsListed X 𝐁 𝐕 r.program
  have hold := kit_oldWords X 𝐁 𝐕 r.program
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hrec : (privRecP X H).run x = r := privRecP_run X H h
  have hsrc : (privSrcI X H).run x = (𝐬𝐟).1 := by
    rw [Program.comp_run, hrec]
    exact privSrcsKP_run X (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hcov hroot hK hdec hsP
  have hforced : (privForcedI X H).run x = (𝐬𝐟).2 := by
    rw [Program.comp_run, hrec]
    exact privForcedKP_run X (concreteCataloguePrograms X) 𝐊 (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hcov hroot hK hdec hsP
  have htag : (plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)).run ((privRecP X H).run x) =
      (Record.plusTagged 𝐂 𝐊 ((privRecP X H).run x)).2 := by
    rw [hrec]
    exact plusTaggedP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) r hinv hf hl hold hcov hroot
  have hwith : (plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).run
      ((privRecP X H).run x) =
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 𝐊 ((privRecP X H).run x)) 𝐊 ((privRecP X H).run x)).2 := by
    rw [hrec]
    exact plusRunsP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) r hinv hf
      hl hold hcov hroot (datumLetterOfP_run X)
  have hflat : 𝐂.flat ((privRecP X H).run x).program = flatD (routeBlocks X).wl ((privRecP X H).run x).program := by
    rw [hrec]; rfl
  have hb := hinv.fixedArity
  rw [← hrec] at hb
  unfold privZstarI
  rw [@privZstarFP_run_added _ 𝐂 (routeBlocks X).wl 𝐊 _ (concPrincipal X) _ _ _ _ (concTL X) _ _ _ _ (concHτ X) 𝐜𝐨𝐝𝐞
    (datumLetterOfP X)
    (datumLetterOfP_run X) _ _ (datumWlP X) (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) 𝐊.arity
    a₀ dflt _ (InputBits D) (privRecP X H) (privSrcI X H) (privForcedI X H) x (datumWlP_run X) hflat htag hwith hb t,
    hrec, hsrc, hforced]

set_option maxHeartbeats 16000000 in
/-- **Off the gate the private expression of an input vanishes** (the vanishing `offZ` of Lemma 14.37 at the inputs
of the run): off the gate `privZstarI` the partial sum of the lifted terms of the private expression vanishes at every
tuple of the domain. -/
theorem privOffZ_run (H : Section14ConcreteParts X Cp W) (a₀ : Fin 𝐐.R.letters) (dflt : Fin 𝐐.labels)
    (x : Input D) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
    (_hd : (𝐃𝐎𝐌 (privEDI X NT H)).run (x, List.ofFn z) = true)
    (hz : (privZstarI X H a₀ dflt).run (x, List.ofFn z) = false) :
    liftSum ((plusTDatum X 𝐑 𝐱).regAlgebra (plusTD_laws X 𝐑 𝐱)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜)
      (twistedResolution (plusTDatum X 𝐑 𝐱) (plusTwist X 𝐑 𝐱)) (fun a => (plusRD X 𝐑 𝐱).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X 𝐑 𝐱).readerCount a)
        (fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 𝐟 𝐜 (routePerm X) l a)) 𝐜𝐨𝐝𝐞
      (plusReaders_le X 𝐑 𝐱) 1 E ps (List.ofFn z) = 0 := by
  cases ho : (H.concrete.pieces.run x).outcome with
  | none => exact absurd hE (privCI_none X NT H ho)
  | some p =>
  obtain ⟨r, root⟩ := p
  have h := ho
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, hroot, hs0, ht0⟩ := outcome_facts 𝐂 𝐊 hinv hp hcl
  have hb : Backward r.program := hinv.backward
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hl := plusCatalogue_wordsListed X 𝐁 𝐕 r.program
  have hold := kit_oldWords X 𝐁 𝐕 r.program
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hc := plusRoot_outcome X Cp.tagPeriod hinv hp hcl
  have readers_complete : ∀ l a, ∑ i, 𝚯 l a i = 1 := fun l a => (𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a
  have complete : ∀ t, ∑ g, 𝚷 t g = 1 := fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 𝐊 r
  -- the public expression and the private expression over the island table of the evaluation
  obtain ⟨Epub, pspub, hEpub⟩ := Record.plusWith_closes 𝐂 𝐒𝐭 𝐊 r hl hold hwt hcov hroot ⟨hs0, ht0⟩
  obtain ⟨E', ps', hE', hsl, hfl, -, -⟩ := matchAt_plusWith_evalWith_kit X 𝐊 hK r hb hwt hcov Epub pspub hEpub
  -- the match of `D⁺` with readers on the legs read backwards
  obtain ⟨Ep, psp, hEp⟩ := Record.plusWith_closes 𝐂 𝐀𝐒 𝐊 r hl hold hwt hcov hroot ⟨hs0, ht0⟩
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
  -- the private expression of the input is the evaluation expression with the caps of the rail
  obtain ⟨E'', ps'', hE'', hl'', hLE⟩ := liftEq_withCaps (A := 𝐀) (dim := (𝐋).dim) (σ := (𝐋).σ) (P := 𝐏) (mat := 𝐌) (Pi := 𝚷)
    (readers := fun a => (plusRD X 𝐑 𝐱).readerCount a) (Θ := 𝚯) (code := 𝐜𝐨𝐝𝐞)
    (hr := plusReaders_le X 𝐑 𝐱) complete readers_complete { 𝐐.X with table := 𝐭𝐛𝐥 }
    (fun w => some (wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (routeRail X) w))
    (fun w e he => ⟨_, rfl, by
      obtain rfl := Option.some.inj he
      exact (value_wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (routeRail X) w).trans
        (value_wordCapAt (plusLo X 𝐑 𝐱) (letterCapOf (plusLo X 𝐑 𝐱) 𝐡𝐝) (fun _ => false) w).symm⟩)
    _ _ E' ps' hE'
  have h1 : CExpr.expandVars 𝐗 (privWsI X NT H x) (privCI X NT H x) =
      CExpr.expandVars 𝐗 (Record.evalProgram 𝐂 𝐄 𝐊 r) (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2 := by
    rw [privWsI, privCI, privEDI_run_some X NT H h]
    exact rec_hexpP0 X 𝐁 𝐕 recordData (privKitED X NT (Cp := Cp)) (routeBlocks X).wl 𝐊 _ 𝐯𝐨 r rfl hwt hcov r
      (privKitED_run X NT H x h)
  have h2 := expandVars_evalWith_tableI X 𝐁 𝐕 𝐊 r hcov hold (Record.exprLegs_inProgram 𝐊 r hwt) 𝐒𝐭 (routeRail X)
  have hE₂ := hE''.symm.trans ((h1.trans h2).symm.trans hE)
  cases hE₂
  -- the lengths
  have hzl : (List.ofFn z).length = ps'.length := by rw [List.length_ofFn]; exact hl''
  have hpl := hl''
  refine ((hLE (List.ofFn z) hzl) 1).symm.trans ?_
  -- the public tuple of the private tuple
  have hsep := sitesSeparate_siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).1 𝐋𝐭
    (kitForced X 𝐁 𝐕) ((plusDataKit X 𝐁 𝐕).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (Record.plusWith 𝐂 𝐒𝐭 𝐊 r).2
    (Record.evalWith 𝐂 𝐄 𝐊 𝐒𝐭 r).2
  obtain ⟨hyl, hyF, -, hyS, -⟩ := pubFill_spec dflt hsep (List.ofFn z) (hzl.trans hsl.symm)
  set yP := pubFill dflt (𝐬𝐟).1 (𝐬𝐟).2 (List.ofFn z) with hyP
  have hyl' : yP.length = pspub.length := hyl.trans hfl
  -- the gate fails at an added position
  have hgate : ¬ ∀ j : ℕ, (𝐬𝐟).1[j]? = some none →
      (List.ofFn z)[j]? = some (pvClosed 𝐂 𝐊 r (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 a₀ dflt yP (addedRank (𝐬𝐟).1 j)) := by
    intro hall
    have h1 := (privZstarI_run X H a₀ dflt x h (List.ofFn z)).mpr hall
    rw [h1] at hz
    cases hz
  push_neg at hgate
  obtain ⟨j, hj, hjne⟩ := hgate
  have hjl : j < ps'.length := hsl ▸ (List.getElem?_eq_some_iff.mp hj).1
  let zP : Fin pspub.length → Fin 𝐐.labels := fun i => yP[i.val]'(hyl'.symm ▸ i.isLt)
  let t' : Fin ps'.length → Fin 𝐐.labels := fun i => (List.ofFn z)[i.val]'(hzl.symm ▸ i.isLt)
  have hzP : List.ofFn zP = yP := by
    apply List.ext_getElem ((List.length_ofFn).trans hyl'.symm)
    intro i h₁ h₂
    simp [zP]
  have ht' : List.ofFn t' = List.ofFn z := by
    apply List.ext_getElem ((List.length_ofFn).trans hzl.symm)
    intro i h₁ h₂
    simp [t']
  have hzS : ∀ j : Fin ps'.length, (𝐬𝐟).1[j.val]? = some none → srcFin (N := pspub.length) (𝐬𝐟).1 j = none := by
    intro j hj
    unfold srcFin
    simp only [hj, Option.bind_some, Option.bind_none]
  have hzF : ∀ (i : Fin pspub.length) (c : Fin 𝐐.labels), forcedFin (𝐬𝐟).2 i = some c → zP i = c := by
    intro i c hic
    have hi : (𝐬𝐟).2[i.val]? = some (some c) := by
      unfold forcedFin at hic
      cases hf : (𝐬𝐟).2[i.val]? with
      | none => rw [hf] at hic; cases hic
      | some o => rw [hf] at hic; cases o with
        | none => cases hic
        | some c' => cases hic; rfl
    have := hyF i.val c hi
    rw [List.getElem?_eq_getElem (hyl'.symm ▸ i.isLt)] at this
    exact Option.some.inj this
  have hzT : ∀ (j' : Fin ps'.length) (i : Fin pspub.length), srcFin (𝐬𝐟).1 j' = some i → t' j' = zP i := by
    intro j' i hji
    have hs : (𝐬𝐟).1[j'.val]? = some (some i.val) := by
      unfold srcFin at hji
      cases hf : (𝐬𝐟).1[j'.val]? with
      | none => rw [hf] at hji; cases hji
      | some o => rw [hf] at hji; cases o with
        | none => cases hji
        | some i' =>
            simp only [Option.bind_some] at hji
            split_ifs at hji with hi'
            cases hji
            rfl
    have := hyS j'.val i.val hs
    rw [List.getElem?_eq_getElem (hyl'.symm ▸ i.isLt), List.getElem?_eq_getElem (hzl.symm ▸ j'.isLt)] at this
    exact (Option.some.inj this).symm
  have hzN : t' ⟨j, hjl⟩ ≠ addedVal (pvClosed 𝐂 𝐊 r (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 a₀ dflt) (𝐬𝐟).1 zP ⟨j, hjl⟩ := by
    intro heq
    apply hjne
    rw [List.getElem?_eq_getElem (hzl.symm ▸ hjl)]
    congr 1
    refine heq.trans ?_
    unfold addedVal
    rw [hzP]
  have key := liftSum_evalWith_eq_zero_of_chains_plus X 𝐑 𝐱 𝐂 𝐄 𝐊 r
    (pvClosed 𝐂 𝐊 r (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 a₀ dflt)
    (printsLegs_concrete X H.concrete h a₀ dflt) (kitForced X 𝐁 𝐕)
    (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) 𝐋𝐭 𝐭𝐛𝐥 hK (kitForced_inclusion_letter X 𝐁 𝐕) (kitForced_eq X 𝐁 𝐕)
    (kit_readout_not_forced X 𝐁 𝐕) (plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕) hlen hc hsP hEpub hEp hE' (fun {u v} E ps hE => matchAt_plusWith_evalWith_kit X 𝐊 hK r hb hwt hcov E ps hE)
    (by
      rw [← evalWith_addStarts 𝐂 𝐄 𝐊 r 𝐒𝐭]
      exact fun {u v} E ps hE => matchAt_plusWith_evalWith 𝐂 𝐄 𝐊 r 𝐋𝐭 𝐢𝐬𝐥 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝚯 𝐭𝐛𝐥 more
        complete readers_complete (kitEvalTable_tr X 𝐁 𝐕) rfl 𝐀𝐒 hwt hcov hmore
        (fun _ _ _ g _ _ => flatW_mem_letters 𝐂 (legWord r.program g))
        (kit_entryGood_detached X 𝚯 readers_complete 𝐊 hK r hb more hmore 𝐀𝐒
          (startsAux_addStarts 𝐂 𝐊 r (startsAux_runStarts 𝐂 𝐊 r))) E ps hE)
    (fun n hn => hn) (plusCatalogue_transColour X 𝐁 𝐕) hcov hold (plusCatalogue_readoutWire_old X 𝐁 𝐕) zP hzF t' hzT ⟨⟨j, hjl⟩, hzS ⟨j, hjl⟩ hj, hzN⟩
  convert key using 1
  all_goals first | exact ht'.symm | (congr 1; exact ht'.symm) | rfl

end SymPlGH.Paper.Section14Record
