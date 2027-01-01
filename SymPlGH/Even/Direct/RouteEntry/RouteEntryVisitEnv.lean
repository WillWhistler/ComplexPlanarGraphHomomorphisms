module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Evaluation.Odd.Record.Even.EvenBaseTabsS
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute

/-!
# The environment of an entry of the route at a tuple, at the frames of a transport visit

See Lemmas 13.25, 14.36 and 14.37.

A base with the tables of a program holds as many tables of the other line keys as the program has nodes
(`EvenProg.BaseTabsS.rest_len`). The data of an entry of the route on a ledger at a tuple of the domain
(`RouteEntryLedgerOpen.tupData`) holds the environment of the walk: it is the environment at the lifts read off the
environment of the entry at the input and the tuple (`routeEntryTupData_env`), its decorated program is the compressed
program of the walk of the input (`routeEntryTupData_P₁`), and its base holds one table of the other line keys at
every node of the typed program (`routeEntryTupData_hrl`). With the context, the fit, the slot data, the tables of the
nodes and the oracle values of the data, these are the facts of the base of the environment read by the probe entry
of a bent transport at the frames of a visit (`transportStripRows_route_visit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoNode DecoProgram Letter Word OExpr Forced dualLetter
  eraseDecorated)

section Rests

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {X : CompressedExpansion R.signature} {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters}
  {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {P : DecoProgram} {D : DecoReading R}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {lr : ℕ → Letter → Fin R.letters} {clr : ℕ → Fin R.letters} {trr : Letter → ℕ → ℕ}
  {tpr : Letter → ℕ → Fin R.signature.coupons}
  {tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M]}
  {toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x]}
  {Or Ir : ℕ → DecoSel R R.Perms} {Gl : List ℕ} {K : ℕ}

/-- **A base with the tables of a program holds one table of the other line keys at every node of the program.** -/
theorem BaseTabsS.rest_len {b : TDBase T Gl}
    (h : BaseTabsS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
      tinr toutr Or Ir Gl K b) :
    b.1.2.length = P.length := by
  rw [h.rests, length_restTabsUpToS]

end Rests

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The expansion of the route with unread rail caps. -/
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
  (routeRail X) (routeTableSide X).table
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
    (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
    (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)

variable {ET : RouteEnvTables X} {d₀' : ℕ} {code₀' : (R₀X).Perms ↪ Fin d₀'} {Γ : Type} [CommGroup Γ]
  [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
  {LT : RouteEntryLedgerTables X Γ k val} (O : RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val LT)
  (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps))
  (z : Fin ps.length → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true)

/-- **The decorated program of the data of an entry at a tuple is the compressed program of the walk of the
input.** -/
theorem routeEntryTupData_P₁ : (O.tupData x hE z hd).P₁ = 𝐏𝐟 x :=
  rfl

/-- **The environment of the data of an entry at a tuple is the environment at the lifts read off the environment of
the entry** (Lemma 14.37): the program of the environment at the lifts at the input of the entry and the
tuple (`henv`, `he`). -/
theorem routeEntryTupData_env :
    (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (XE) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) 𝔞 code₀').run
      ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z)) = (O.tupData x hE z hd).e := by
  rw [(O.tupData x hE z hd).henv]
  exact (O.tupData x hE z hd).he

open SymPlGH.Evaluation.Odd.Record.EvenProg
open SymPlGH.Record.Direct.CompileProg (lensOf)

local notation "TTp" => typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x)
local notation "TEnv" => (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (XE)
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X))
  𝔞 code₀').run ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z))
local notation "TTr" => stateTrT (routeKeyData X (routeTyping X)) (routePerm X) (RouteCurTD X) (routeM₀ X)

/-- **The environment of an entry at a tuple of the domain, at the frames of a transport visit**
(Lemma 14.37): the context,
its fit to the reading of the data, the slots, the slot bound, one table of the other line keys at every node, the node
tables, the turn and input tokens and the references of the turn oracle. -/
theorem routeEntry_transportEnvironment :
    let t := O.tupData x hE z hd
    let tp := TTp
    let dr := tdReading t.D₀ (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X))
      (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜) t.vz t.P₁ 𝔞 t.κ
    let e := TEnv
    e.2.2.1.1.1 = (tp, lensOf tp, t.vals) ∧
    DCtx.Fits (tp, lensOf tp, t.vals) dr ∧
    (∀ j, e.2.2.1.1.2.1.getD j emptySlots =
      wordSlots t.Ks dr ((tp).word j)) ∧
    1 ≤ t.Ks ∧
    e.2.2.1.2.length = (tp).length ∧
    (∀ j, j < (tp).length → ntAt e.2.2.1.1.2.2.1 j = sumTab LT.Gl (wordSum (TTr) dr ((tp).word j))) ∧
    (∀ off, otAt e.2.2.2.2.1 off = (t.Or off).tokens) ∧
    (∀ off, otAt e.2.2.2.2.2 off = (t.Ir off).tokens) ∧
    (∀ off, NoDupRef (t.Or off)) := by
  intro t tp dr e
  dsimp only [e]
  rw [routeEntryTupData_env X d Cp finite O x hE z hd]
  with_reducible exact ⟨t.hctx, t.hfits, t.hsl, t.hks, EvenProg.BaseTabsS.rest_len t.hT, t.hT.nodes, t.hT.turns,
    t.hT.inputs, t.hOr⟩

local notation "𝐑" => routeTyping X
local notation "𝐇" => routeCouponsAt X (routeTyping X)
local notation "𝛋" => routeKeyData X (routeTyping X)
local notation "LBℓ" => EvenProg.scalarLedgerOps Γ k

include O in
/-- **The global facts of the ledger of an entry** (Lemma 14.37): the covers of the gate and identity tables, the
blocks of the rows, the closure of the state list under the transports and the last currents, the state programs and
the gate and identity programs with their weight bounds. -/
theorem routeEntry_transportLedger :
    (∀ E, (∃ i, (routeGateFam (routeTD X 𝐑) 𝐇 (routePerm X) (routeTypedCouponsOf X 𝐑) 𝐟 𝐜
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X 𝐑) (routeCur_tr X 𝐑) (routeM₀_mem X)) i = E) →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2)
        (h : (routeTDatum X).Perms), ∃ a, LT.Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ LT.Pt.lout a = E.2.1) ∧
    (∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : LT.Pt.Entry, LT.Pt.Represents e ((routeMLs X).prow
        (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c)) ∧
    (∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP LT.Pt.rep ((routeMLs X).prow e ℓ h sv ev c)) ∧
    (∀ a N, N ∈ LT.Gl → stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N ∈ LT.Gl) ∧
    (∀ a, a < (TTp).length → ∀ b, lastCur (pw (eraseDecorated (TTp)) a b) ∈ LT.Gl) ∧
    (∀ N, N ∈ LT.Gl → LT.clP.run N = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) N) ∧
    (LT.clP.run 0 = stateCl (routeTD X 𝐑) (routePerm X) (RouteCurTD X) (routeM₀ X) 0) ∧
    (∀ a N, LT.trProgram.run (a, N) = stateTrT 𝛋 (routePerm X) (RouteCurTD X) (routeM₀ X) a N) ∧
    (∀ a N h, (routeGateEPT X LBℓ LT.Pt).run (a, N, h) = (routeGateET X LBℓ LT.Pt) a N h) ∧
    (∀ s' t c, (routeIdEPT X LBℓ LT.Pt).run (s', t, c) = (routeIdET X LBℓ LT.Pt) s' t c) ∧
    (∀ a N h, LT.Pt.plw (LBℓ).wt ((routeGateET X LBℓ LT.Pt) a N h) ≤ (routeGateWBT X LBℓ LT.Pt)) ∧
    (∀ s' t c, LT.Pt.pew (LBℓ).wt ((routeIdET X LBℓ LT.Pt) s' t c) ≤ (routeIdWBT X LBℓ LT.Pt)) := by
  refine ⟨O.hcovGL, O.hcovIL, O.hprowBL, ?_, ?_, fun N _ => O.hclL N, O.hclL 0, O.htrPL,
    routeGateEPT_run X LBℓ LT.Pt, routeIdEPT_run X LBℓ LT.Pt,
    plw_routeGateET_le X LBℓ LT.Pt, pew_routeIdET_le X LBℓ LT.Pt⟩
  · rw [O.hGlL]
    exact routeGlTD_tr X (routeTyping X)
  · rw [O.hGlL]
    exact routeLastCur_td X (routeWord_hmate X) (routeWord_hdual X) (𝐏𝐟 x)
local notation "𝐝𝐒𝐭" => routeFamD₀ X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
  (routeReaders_pos X (routeML X)) x (List.ofFn z)

end Route
end SymPlGH.Record.Direct
