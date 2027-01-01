module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryZstar
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTablesOf
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafNodes
public import SymPlGH.Even.Direct.Route.RouteSlotDefault
public import SymPlGH.Even.Direct.DatumLetterP
public import SymPlGH.Evaluation.Odd.Record.RootColumn

/-!
# The premises of the entry of the route at the tables of its entries

Lemmas 14.34, 14.36 and 14.37.

At the tables of the entries of the route (`routeEntryTables`) the premises of an entry on a covering ledger
(`RouteEntryLedgerOpen`) are those of the tables (the rows of the banks, the identities, the occurrences, the leaves,
the probe tables, the programs of the leaves, the currents, the fallbacks and the carrying coupons:
`routeEntryTables_*`), the slot `routeS₀`, the forced read caps (`routeTD_capsForced`), the block of the reading
(`routeC₀`, `routeC₀_spec`), the letter program (`EvenDatumCore.loProgram_run`), the leaves of the walks
(`routeEntry_leafNodes`), the program of the carried positions of the entry (`routeEntryZstarP`), and the gate of the
entry: the vanishing of the lifted record off the carried positions and the inputs of the root at its oracle words where
they are carried (`RouteEntryGateIn`). With the gate on every covering ledger these give the premises of the entry of
the route (`routeEntryOpenRoute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.UnitEquation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

universe u v

/-- **The domain of a dependent function type**: the type `α` of the arguments of `f : (a : α) → β a`. -/
abbrev PiDom {α : Sort u} {β : α → Sort v} (_f : (a : α) → β a) : Sort u := α

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

attribute [local irreducible] Forced routeEntryEnvL

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The block of the reading of the typed datum of the route** (Lemma 14.34, `MoritaLines.exists_readingBlock`). -/
def routeC₀ : Fin (routeML X).blocks := (routeML X).exists_readingBlock.choose

/-- **The reading of the typed datum of the route vanishes on the other blocks** (`MoritaLines.exists_readingBlock`). -/
theorem routeC₀_spec : ∀ c, c ≠ routeC₀ X → (routeTDatum X).readOf ((routeML X).blockUnit c) = 0 :=
  (routeML X).exists_readingBlock.choose_spec.2

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType) (ET : RouteEnvTables X) {d₀' : ℕ}
  (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')

set_option quotPrecheck false
set_option hygiene false
attribute [local instance] Classical.propDecidable routeLabelsFintype

/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)

/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "HRX" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)

/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)

/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)

/-- The lifted record of the route. -/
local notation "RECOF" => fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X)
  (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (routeReaders X) (HRX) 1 E ℓ

/-- **The premises of an entry of the route on a covering ledger at the tables of the entries, as a function of the
remaining ones** (`RouteEntryLedgerOpen` at the tables `routeEntryTables` on the ledger): the slot `routeS₀`, the
forced read caps and the block of the reading. -/
abbrev routeEntryLedgerHead (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) :=
  RouteEntryLedgerOpen.mk (X := X) (d := d) (Cp := Cp) (finite := finite) (ET := ET) (code₀' := code₀') (Γ := Γ)
    (k := k) (val := val) (LT := (routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeS₀ X)
    (by kernel_exact routeTD_capsForced X) (routeC₀ X)

/-- **The premises of an entry of the route on a covering ledger at the tables of the entries, as a function of the
inputs of the root** (Lemmas 14.36 and 14.37): at the program of the carried positions of the entry
(`routeEntryZstarP`) and the vanishing of the lifted record off them, the block of the reading (`routeC₀_spec`), the
letter program (`EvenDatumCore.loProgram_run`), one slot of the environment, the facts of the tables of the entries
(`routeEntryTables_*`), the leaves of the walks (`routeEntry_leafNodes`) and the premises of the entries at the
tuples, which have no fields. -/
abbrev routeEntryLedgerRest (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x) =
        some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true
        → (routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env).run
        (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
        (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0) :=
  routeEntryLedgerHead X d Cp finite Ct rawt ET code₀' Γ k val hval
    (routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env) offZ
    (by kernel_exact routeC₀_spec X)
    (fun a => EvenDatumCore.loProgram_run (routeDatumAt X (routeTyping X)) a) le_rfl
    (by kernel_exact routeEntryTables_hidBank X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hidValL X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hidValE X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hrepL X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hrepRL X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_K X d Cp finite Ct rawt Γ k val hval)
    (@routeEntry_leafNodes _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite)
    (by kernel_exact routeEntryTables_leafFlag X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_leafP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_LK X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_Gl X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_clP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_trP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_cupFbP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_capFbP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_trFbP X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_FbW X d Cp finite Ct rawt Γ k val hval)
    (routeEntryTables_hPt X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_carries X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_leafScales X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_readRows X d Cp finite Ct rawt Γ k val hval)
    (routeEntryTables_inLinesT X d Cp finite Ct rawt Γ k val hval)
    (routeEntryTables_inLinesL X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hcovG X d Cp finite Ct rawt Γ k val hval)
    (by kernel_exact routeEntryTables_hcovI X d Cp finite Ct rawt Γ k val hval)
    (routeEntryTables_hprowB X d Cp finite Ct rawt Γ k val hval)
    (fun _ {_ _} _ _ _ => ⟨⟩)

/-- **The gate of an entry of the route on a covering ledger** (Lemmas 14.34, 14.36 and 14.37): at the program of
the carried positions of the entry (`routeEntryZstarP`), the vanishing of the lifted record at the tuples of the
domain whose positions are not carried (`offZ`), and the inputs of the root of the evaluator at their oracle words at
the tuples whose positions are carried (`hrootInL`), at the tables of the entries of the route. -/
structure RouteEntryGateIn (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) : Type 1 where
  /-- The lifted record vanishes at the tuples of the domain whose positions are not carried. -/
  offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x) =
      some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true
      → (routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env).run
      (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
      (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0
  /-- The inputs of the root at their oracle words where the positions are carried. -/
  hrootInL : PiDom (routeEntryLedgerRest X d Cp finite Ct rawt ET code₀' Γ k val hval offZ)

variable {X d Cp finite Ct rawt ET code₀'} in
/-- **The premises of an entry of the route on a covering ledger from its gate** (`routeEntryLedgerRest`). -/
def RouteEntryGateIn.ledgerOpen {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    {hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c}
    (G : RouteEntryGateIn X d Cp finite Ct rawt ET code₀' Γ k val hval) :
    RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) :=
  routeEntryLedgerRest X d Cp finite Ct rawt ET code₀' Γ k val hval G.offZ G.hrootInL

/-- **The premises of the entry of the route** (Lemma 14.37): at the tables of the entries of the
route (`routeEntryTables`), the premises of an entry on every covering ledger from the gate of the entry there
(`RouteEntryGateIn.ledgerOpen`). -/
def routeEntryOpenRoute
    (G : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteEntryGateIn X d Cp finite Ct rawt ET code₀' Γ k val hval) :
    RouteEntryOpen X d Cp finite ET code₀' (routeEntryTables X d Cp finite Ct rawt) where
  ledger Γ _ _ k val hcov := (G Γ k val hcov).ledgerOpen

end Route

end SymPlGH.Record.Direct
