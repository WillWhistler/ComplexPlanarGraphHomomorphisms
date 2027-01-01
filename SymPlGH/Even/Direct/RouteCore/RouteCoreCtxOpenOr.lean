module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenFields
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteE
public import SymPlGH.Even.Direct.Route.RouteKeptBridge
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRw

/-!
# The oracle of the base of an entry of the route at the programs of its parts

Lemma 14.37.

Two expansions over the datum that differ only in their tables, agreeing at the words of the table nodes of an
expression, give it the same lifts of the turn coordinates (`slotLiftsC_congr_tables`); so the expansion of the route at
the kept table of the data of the island cores and at the table of the route give an expression whose leaves read the
words of the leaves the same lifts (`RouteIslandC.slotLiftsC_keptTable`).

At every input `x` and tuple `y`, the turns of an entry computed by the programs of its parts are the merged table of
the walk split by the kinds of its word nodes (`routeEnvParts_turns`), their values are the values of the group words
of the walk at the leaves of `y` (`routeEnvParts_vals`), and so below the number of word nodes the oracle of the base
of the entry at the kept table is the typed oracle of the walk at `y` (`routeEnvParts_hOr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns

/-! ## The lifts of the turn coordinates over two tables -/

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])

/-- **The lifts of the turn coordinates of an expression agree** over two expansions whose tables agree at the words
of its table nodes. -/
theorem slotLiftsC_congr_tables {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT R.letters G)
    (outP : CExpr R.signature → G) :
    ∀ (ρ : G) (c : CExpr R.signature),
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      slotLiftsC TL (datumExpansionAt lo hd rail table') ws
          (turnCoords (datumExpansionAt lo hd rail table') letterCup ws) outP ρ c =
        slotLiftsC TL (datumExpansionAt lo hd rail table) ws
          (turnCoords (datumExpansionAt lo hd rail table) letterCup ws) outP ρ c
  | ρ, .comp f g, h => by
      simp only [slotLiftsC, slotLiftsC_congr_tables TL outP ρ f h.1, slotLiftsC_congr_tables TL outP ρ g h.2]
  | ρ, .tensor f g, h => by
      simp only [slotLiftsC, slotLiftsC_congr_tables TL outP ((outP g)⁻¹ * ρ) f h.1,
        slotLiftsC_congr_tables TL outP ρ g h.2]
  | ρ, .table l s t, h => by
      simp only [slotLiftsC, nodeSlotLifts, expandVars_congr_tables lo hd rail table table' ws (.table l s t) h,
        turnCoords_congr_tables lo hd rail table table' ws letterCup (.table l s t) h]
  | ρ, .identity q, h => by
      simp only [slotLiftsC, nodeSlotLifts, expandVars_congr_tables lo hd rail table table' ws (.identity q) h,
        turnCoords_congr_tables lo hd rail table table' ws letterCup (.identity q) h]
  | ρ, .cup q, h => by
      simp only [slotLiftsC, nodeSlotLifts, expandVars_congr_tables lo hd rail table table' ws (.cup q) h,
        turnCoords_congr_tables lo hd rail table table' ws letterCup (.cup q) h]
  | ρ, .cap q, h => by
      simp only [slotLiftsC, nodeSlotLifts, expandVars_congr_tables lo hd rail table table' ws (.cap q) h,
        turnCoords_congr_tables lo hd rail table table' ws letterCup (.cap q) h]
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

end Congr

/-! ## At the kept table of the data of the island cores -/

section Kept

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **An expression whose leaves read the words of the leaves has the same lifts of the turn coordinates at the kept
table and at the table of the route.** -/
theorem slotLiftsC_keptTable (railT : Letter → Bool) {RT : RecordDatum L} {G : Type} [Group G]
    (TL : LiftedLetters RT (C.datum f conj).letters G) (ws : WordProgram) (outP : CExpr (C.datum f conj).signature → G)
    (ρ : G) (c : CExpr (C.datum f conj).signature) (h : LeafNodesAt D.leafL D.Zs ws c) :
    slotLiftsC TL (C.routeExpansion f conj railT D.keptTable) ws
        (turnCoords (C.routeExpansion f conj railT D.keptTable)
          (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) outP ρ c =
      slotLiftsC TL (C.routeExpansion f conj railT table) ws
        (turnCoords (C.routeExpansion f conj railT table)
          (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) outP ρ c := by
  unfold EvenDatumCore.routeExpansion
  exact slotLiftsC_congr_tables C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT table D.keptTable ws
    (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) TL outP ρ c
    (tablesAll_imp (fun _ _ _ hl => D.keptTable_eq hl) c ((leafNodesAt_iff_tablesAll D.leafL D.Zs ws c).1 h))

end RouteIslandC

end Kept

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TLab) (coreOf := CO) LO
local notation "SK" => routeEnvS X d Cp finite
local notation "SSt" => routeEnvSs X d Cp finite
local notation "RDs" => routeEnvRd X d Cp finite
local notation "PFE" => routeFamPf X PFf HP (fun _ => TPr) SSt RDs SK
local notation "CFE" => routeFamCf X PFf HP SK
local notation "TME" => routeFamTm X PFf HP (fun _ => TPr) SSt RDs SK
local notation "WOE" => routeFamWo X PFf HP (fun _ => TPr) SSt RDs SK
local notation "WPE" => routeFamWp X PFf HP (fun _ => TPr) SSt RDs SK
local notation "TLL" => routeLiftedL 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X)
local notation "HR₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐘" => List (Fin (textLabelCount (routeTDatum X)))

attribute [local irreducible] routeFamPf routeFamCf WordNodesFit

/-- **The expression of an entry at an input and a tuple** is the compiled expression of the decorated replay of the
walk (Lemma 14.37; `routeEnv_expr`). -/
theorem routeEnvExprP_run_at (x : Input D) (y : 𝐘) :
    (routeEnvExprP X d Cp finite).run (x, y) =
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TLab CO
        (routeRail X) (respellState (PF x))).1 := by
  simp only [routeEnvExprP, Program.comp_run, projectFirst_run]
  exact routeEnv_expr X d Cp finite x

/-- **The turns of an entry at the programs of its parts are the merged table of the walk split by the kinds of its
word nodes** (Lemma 14.37), at a program of the strip labels computing the island strips. -/
theorem routeEnvParts_turns (stripLP : Program ℕ Bool NB BB) (hstripLP : ∀ l, stripLP.run l = routeStripL X l)
    (x : Input D) (y : 𝐘) :
    entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
        (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) TLab stripLP
        (x, y) =
      TME x := by
  have hs : stripLP.run = routeStripL X := funext hstripLP
  unfold entryTurns
  rw [routeEnvSharedP_run_at X d Cp finite x y, routeEnvPcP_run_at X d Cp finite x y,
    routeEnvPhiP_run_at X d Cp finite x y, routeEnvOrigTP_run_at X d Cp finite x y,
    routeEnvExprP_run_at X d Cp finite x y, routeRailProgram_run_eq X, hs]
  kernel_refl

/-- **The values of the members of the turns of an entry at the programs of its parts are the values of the group
words of the walk at the leaves of the tuple** (Lemma 14.37; `routeWordVals_getD`), over any expansion with the
letters of the route. -/
theorem routeEnvParts_vals (Xk : CompressedExpansion (routeRd X).signature)
    (hXk : Xk.letterOf = (routeEx X).letterOf) (x : Input D) (y : 𝐘) :
    entryVals (textLabelCode (routeTDatum X)) TLL Xk 𝔞 (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite)
        (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
        (routeEnvOrigTP X d Cp finite) (x, y) =
      fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (WOE x) (liftLeaf TLL
        (textLabelCode (routeTDatum X)) (EvenProg.outPC TLL (routeEx X) (eraseDecorated (PFE x))) (CFE x) y)
        m).left := by
  funext k
  simp only [entryVals]
  rw [routeWordVals_getD (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul),
    routeEnvSharedP_run_at X d Cp finite x y, routeEnvPcP_run_at X d Cp finite x y,
    routeEnvPhiP_run_at X d Cp finite x y, routeEnvOrigTP_run_at X d Cp finite x y,
    routeEnvExprP_run_at X d Cp finite x y, routeRailProgram_run_eq X, outPC_congr _ TLL hXk]
  kernel_refl

/-- **The oracle of the base of an entry at the kept table is the typed oracle of the walk** below the number of word
nodes (Lemma 14.37; `routeOracleExt_of_lt`): at the programs of the parts of
the entry, a program of the strip labels computing the island strips, and data of the island cores whose leaves the
expression of the walk reads on their words. The field `hOr` of the open facts of a context. -/
theorem routeEnvParts_hOr {s : Letter → Equiv.Perm (ClassVariant D DL DR C)} {laws : (𝐂.datum 𝐟 𝐜).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    {M : MoritaLines (𝐂.datum 𝐟 𝐜) laws} {rail : Letter → Bool} {TR : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature} {states : Set MacroState}
    (RI : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 s laws B M rail (routeTableSide X).table TR NT states)
    (stripLP : Program ℕ Bool NB BB) (hstripLP : ∀ l, stripLP.run l = routeStripL X l) (x : Input D)
    (hleafN : LeafNodesAt RI.leafL RI.Zs (eraseDecorated (PFE x)) (CFE x)) (y : 𝐘) (k : ℕ)
    (hk : k < nWord (CFE x)) :
    routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail X) RI.keptTable TLL HR₀ (eraseDecorated (PFE x)) (PFE x)
        (entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
          (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) TLab stripLP
          (x, y))
        (entryVals (textLabelCode (routeTDatum X)) TLL (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) RI.keptTable) 𝔞
          (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
          (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) (x, y))
        RI.leafL (CFE x) k =
      rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (𝐂₀.datum 𝐟 𝐜).readerCount
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (routeEx X)
        HR₀ (routeSlotTwistR X) (PFE x) (CFE x) (TME x) (WOE x) (WPE x) y k := by
  have hS := RI.slotLiftsC_keptTable (routeRail X) TLL (eraseDecorated (PFE x))
    (EvenProg.outPC TLL (routeEx X) (eraseDecorated (PFE x))) 1 (CFE x) hleafN
  have e0 := routeOracleExt_of_lt (C := 𝐂₀) (f := 𝐟) (conj := 𝐜) (rail := routeRail X) (table := RI.keptTable)
    (TL := TLL) (hreaders₀ := HR₀) (ws := eraseDecorated (PFE x)) (P := PFE x)
    (turns := entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
      (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) TLab stripLP (x, y))
    (val := entryVals (textLabelCode (routeTDatum X)) TLL (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) RI.keptTable) 𝔞
      (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
      (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) (x, y))
    (isLeaf := RI.leafL) (c := CFE x) hk
  have hT : @Eq (List (ℕ × DecoSel (𝐂₀.datum 𝐟 𝐜) ℕ))
      (entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
        (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) TLab stripLP
        (x, y)) (TME x) := by
    kernel_exact routeEnvParts_turns X d Cp finite stripLP hstripLP x y
  rw [e0]
  simp only [hT,
    routeEnvParts_vals X d Cp finite (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) RI.keptTable) rfl x y]
  rw [outPC_congr _ TLL (rfl : (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) RI.keptTable).letterOf = (routeEx X).letterOf)]
  rw_kernel hS
  kernel_refl

end Route

end SymPlGH.Record.Direct
